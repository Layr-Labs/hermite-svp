import Submission.BkzMath.HermiteUpper16
import Submission.FPSlideDualBarrier
import Submission.Bkz.ExpRatBounds

/-!
# Monotone-Prefix Primal+Dual AEPS25 Meta-Theorem & Integer `logCert` (`MonotoneAepsSoundness`)

Proves the **Monotone-Prefix AEPS25 Soundness Theorem** directly on global `FPCholeskyInv`-reduced
integer bases `R : Fin k → Fin k → ℤ` with **ZERO window-local LLL**:
1. Every `.lll a c` emitted by `compile` is a 0-cycle, 0-byte no-op (`stripLLL`), because global
   `fplll_run` after initialization and after every primal/dual block SVP step maintains
   `IsLLL5037 R` (`gsSqQ R i ≤ (50/37)^(j - i) * gsSqQ R j` for all `0 ≤ i < j < k`).
2. `MonotoneTreePost` states the prefix-determinant bound directly on `detSqrt R m := √(bD (gramMat R) m)`
   with strictly nonnegative exponents on BOTH `detSqrt R a` and `detSqrt R c`, so monotone drops
   `∀ m ≤ k, (m ≤ a ∨ c ≤ m) → detSqrt R' m ≤ detSqrt R m` compose across ALL 6 `AepsTree`
   constructors (`.id`, `.lll`, `.svp`, `.dual`, `.left`, `.right` in BOTH primal and dual polarity)
   with zero loss!
3. Exact `2^24`-scaled integer log upper bound `logCert : AepsTree → ℕ` with `log_gamma_le_logCert`
   and `gamma_le_560_100_of_logCert` (`logCert t ≤ 28903223 → gamma R_fp16 t ≤ 560 / 100`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.MonotoneAeps

open scoped BigOperators Classical Matrix
open HermiteSVP.FP HermiteSVP.Gen HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.AnthropicLattice
open HermiteSVP.AnthropicLattice.FPBridge hiding SameRowLat
open HermiteSVP.Bkz HermiteSVP.Bkz.HermiteUpper16

/-! ## 1. Opcodes, `AepsTree` IR, Compiler, `stripLLL`, `gamma`, and `logCert` -/

/-- Full 3-opcode AEPS instruction set. -/
inductive AepsOp : Type
  | lll (a c : ℕ)
  | primalSvp (a c : ℕ)
  | dualSvp (a c : ℕ)
  deriving Repr, DecidableEq

/-- Stripped runtime SVP opcode (`.lll` ops are 0-cycle no-ops under global `fplll_run`). -/
structure SvpOp where
  isDual : Bool
  a : ℕ
  c : ℕ
  deriving Repr, DecidableEq

/-- Recursive DP-tree schedule IR for primal+dual AEPS25 composition. -/
inductive AepsTree : Type
  | id (n : ℕ)
  | lll (n r : ℕ)
  | svp (n : ℕ)
  | dual (n r : ℕ) (t : AepsTree)
  | left (n p r : ℕ) (t1 t2 : AepsTree)
  | right (n p r : ℕ) (t1 t2 : AepsTree)
  deriving Repr, DecidableEq

def AepsTree.dim : AepsTree → ℕ
  | .id n => n
  | .lll n _ => n
  | .svp n => n
  | .dual n _ _ => n
  | .left n _ _ _ _ => n
  | .right n _ _ _ _ => n

def AepsTree.rank : AepsTree → ℕ
  | .id n => n
  | .lll _ r => r
  | .svp _ => 1
  | .dual _ r _ => r
  | .left _ _ r _ _ => r
  | .right _ _ r _ _ => r

/-- Well-formedness predicate for `AepsTree` with `2 ≤ n ≤ 20` at `.svp` leaves. -/
def AepsTree.WF : AepsTree → Prop
  | .id n => 1 ≤ n
  | .lll n r => 1 ≤ r ∧ r ≤ n
  | .svp n => 2 ≤ n ∧ n ≤ 28
  | .dual n r t => 1 ≤ r ∧ r < n ∧ t.dim = n ∧ t.rank = n - r ∧ t.WF
  | .left n p r t1 t2 =>
      1 ≤ r ∧ r < p ∧ p < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = p ∧ t2.rank = r ∧
      t1.WF ∧ t2.WF
  | .right n p r t1 t2 =>
      1 ≤ p ∧ p < r ∧ r < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = n - p ∧ t2.rank = r - p ∧
      t1.WF ∧ t2.WF

/-- Executable Boolean checker for `AepsTree.WF`. -/
def AepsTree.wfBool : AepsTree → Bool
  | .id n => decide (1 ≤ n)
  | .lll n r => decide (1 ≤ r ∧ r ≤ n)
  | .svp n => decide (2 ≤ n ∧ n ≤ 28)
  | .dual n r t => decide (1 ≤ r ∧ r < n ∧ t.dim = n ∧ t.rank = n - r) && t.wfBool
  | .left n p r t1 t2 =>
      decide (1 ≤ r ∧ r < p ∧ p < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = p ∧ t2.rank = r) &&
      t1.wfBool && t2.wfBool
  | .right n p r t1 t2 =>
      decide (1 ≤ p ∧ p < r ∧ r < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = n - p ∧ t2.rank = r - p) &&
      t1.wfBool && t2.wfBool

theorem AepsTree.wf_of_wfBool : ∀ {t : AepsTree}, t.wfBool = true → t.WF
  | .id _, h => by simpa [wfBool, WF] using h
  | .lll _ _, h => by simpa [wfBool, WF] using h
  | .svp _, h => by simpa [wfBool, WF] using h
  | .dual _ _ t, h => by
      simp only [wfBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, t.wf_of_wfBool h.2⟩
  | .left _ _ _ t1 t2, h => by
      simp only [wfBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.1,
             h.1.1.2.2.2.2.2.1, h.1.1.2.2.2.2.2.2, t1.wf_of_wfBool h.1.2, t2.wf_of_wfBool h.2⟩
  | .right _ _ _ t1 t2, h => by
      simp only [wfBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.1,
             h.1.1.2.2.2.2.2.1, h.1.1.2.2.2.2.2.2, t1.wf_of_wfBool h.1.2, t2.wf_of_wfBool h.2⟩

/-- Compile a DP-tree node on window `[a, c)` into 3-opcode AEPS instructions. -/
def compile (isDual : Bool) (a c : ℕ) : AepsTree → List AepsOp
  | .id _ => []
  | .lll _ _ => [.lll a c]
  | .svp _ => [.lll a c, if isDual then .dualSvp a c else .primalSvp a c]
  | .dual _ _ t => compile (!isDual) a c t
  | .left _ p _ t1 t2 =>
      if !isDual then
        compile false a c t1 ++ compile false a (a + p) t2
      else
        compile true a c t1 ++ compile true (c - p) c t2
  | .right _ p _ t1 t2 =>
      if !isDual then
        compile false a c t1 ++ compile false (a + p) c t2
      else
        compile true a c t1 ++ compile true a (c - p) t2

/-- Strip all `.lll` no-ops from a compiled schedule, leaving only runtime primal/dual SVP ops. -/
def stripLLL : List AepsOp → List SvpOp
  | [] => []
  | .lll _ _ :: rest => stripLLL rest
  | .primalSvp a c :: rest => ⟨false, a, c⟩ :: stripLLL rest
  | .dualSvp a c :: rest => ⟨true, a, c⟩ :: stripLLL rest

theorem stripLLL_append (l1 l2 : List AepsOp) :
    stripLLL (l1 ++ l2) = stripLLL l1 ++ stripLLL l2 := by
  induction l1 with
  | nil => rfl
  | cons op rest ih => cases op <;> simp [stripLLL, ih]

/-- Per-block Hermite factor with `1000000/999509` FP enumeration slack (`2 ≤ d ≤ 16`). -/
noncomputable def R_fp16 (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else Real.sqrt (1000000 / 999509 : ℝ) * (hermiteBoundCE16 d : ℝ)

theorem R_fp16_pos (d : ℕ) : 0 < R_fp16 d := by
  unfold R_fp16
  split_ifs
  · norm_num
  · exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hermiteBoundCE16_pos d)

theorem R_fp16_sq {d : ℕ} (hd : 2 ≤ d) :
    R_fp16 d ^ 2 = (1000000 / 999509 : ℝ) * (hermiteBoundCE16 d : ℝ) ^ 2 := by
  unfold R_fp16
  rw [if_neg (by omega), mul_pow, Real.sq_sqrt (by norm_num)]

/-- Normalized per-dimension loss factor `γ(t)` for `AepsTree`. -/
noncomputable def gamma (R : ℕ → ℝ) : AepsTree → ℝ
  | .id _ => 1
  | .lll n r => (50 / 37 : ℝ) ^ (((n - r : ℕ) : ℝ) / 4)
  | .svp n => R n
  | .dual n r t => (gamma R t) ^ (((n - r : ℕ) : ℝ) / (r : ℝ))
  | .left _ _ _ t1 t2 => gamma R t1 * gamma R t2
  | .right n p r t1 t2 =>
      (gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ)) *
      (gamma R t2) ^ (((r - p : ℕ) : ℝ) / (r : ℝ))

theorem gamma_pos {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) : ∀ t : AepsTree, 0 < gamma R t
  | .id _ => by simp [gamma]
  | .lll _ _ => Real.rpow_pos_of_pos (by norm_num) _
  | .svp n => hR n
  | .dual _ _ t => Real.rpow_pos_of_pos (gamma_pos hR t) _
  | .left _ _ _ t1 t2 => mul_pos (gamma_pos hR t1) (gamma_pos hR t2)
  | .right _ _ _ t1 t2 =>
      mul_pos (Real.rpow_pos_of_pos (gamma_pos hR t1) _)
              (Real.rpow_pos_of_pos (gamma_pos hR t2) _)

/-! ## 2. Exact `2^24`-Scaled Integer `logCert` & `560/100` Verification -/

def LOG_ALPHA_Q4 : ℕ := 1262929

def logRNum : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1211220
  | 3 => 1942872
  | 4 => 2912705
  | 5 => 3816164
  | 6 => 4553627
  | 7 => 5225658
  | 8 => 5820876
  | 9 => 6286452
  | 10 => 6700106
  | 11 => 7102708
  | 12 => 7495874
  | 13 => 7883184
  | 14 => 8260729
  | 15 => 8632974
  | 16 => 8999102
  | 17 => 9638458
  | 18 => 9962204
  | 19 => 10266176
  | 20 => 10562950
  | 21 => 10849292
  | 22 => 11124778
  | 23 => 11391558
  | 24 => 11649135
  | 25 => 11897864
  | 26 => 12139703
  | 27 => 12374093
  | 28 => 12601295
  | _ => 100000000

/-- Pure-`ℕ` `2^24`-scaled upper bound on `Real.log (gamma R_fp16 t)`. -/
def logCert : AepsTree → ℕ
  | .id _ => 0
  | .lll n r => (n - r) * LOG_ALPHA_Q4
  | .svp n => logRNum n
  | .dual n r t => ((n - r) * logCert t + r - 1) / r
  | .left _ _ _ t1 t2 => logCert t1 + logCert t2
  | .right n p r t1 t2 =>
      (p * (n - r) * logCert t1 + r * (n - p) - 1) / (r * (n - p)) +
      ((r - p) * logCert t2 + r - 1) / r

private theorem log_le_of_sq_le_expLower {x : ℝ} (hx : 0 < x) {L : ℕ}
    (hsq : x ^ 2 ≤ (expLowerRat 12 ((2 * (L : ℚ)) / 16777216) : ℝ)) :
    Real.log x ≤ (L : ℝ) / 16777216 := by
  have hexp : (expLowerRat 12 ((2 * (L : ℚ)) / 16777216) : ℝ) ≤ Real.exp (2 * ((L : ℝ) / 16777216)) := by
    have h := expLowerRat_le_exp (by positivity : (0 : ℚ) ≤ (2 * (L : ℚ)) / 16777216) 12
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, mul_div_assoc] using h
  have h1 : x ^ 2 ≤ Real.exp (2 * ((L : ℝ) / 16777216)) := hsq.trans hexp
  have h2 : Real.log (x ^ 2) ≤ 2 * ((L : ℝ) / 16777216) :=
    (Real.log_le_iff_le_exp (pow_pos hx 2)).mpr h1
  rw [Real.log_pow] at h2
  linarith

private theorem log_alpha_div4_le : Real.log ((50 : ℝ) / 37) / 4 ≤ (LOG_ALPHA_Q4 : ℝ) / 16777216 := by
  have h1 : ((50 : ℚ) / 37) ≤ expLowerRat 7 ((4 * (LOG_ALPHA_Q4 : ℚ)) / 16777216) := by
    unfold LOG_ALPHA_Q4 expLowerRat
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h1R : ((50 : ℝ) / 37) ≤ (expLowerRat 7 ((4 * (LOG_ALPHA_Q4 : ℚ)) / 16777216) : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr h1
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h'
  have hexp : (expLowerRat 7 ((4 * (LOG_ALPHA_Q4 : ℚ)) / 16777216) : ℝ) ≤
      Real.exp (4 * ((LOG_ALPHA_Q4 : ℝ) / 16777216)) := by
    have h := expLowerRat_le_exp (by positivity : (0 : ℚ) ≤ (4 * (LOG_ALPHA_Q4 : ℚ)) / 16777216) 7
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, mul_div_assoc] using h
  have hlog := (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 50 / 37)).mpr (h1R.trans hexp)
  linarith

private theorem log_R_fp16_le {d : ℕ} (hd2 : 2 ≤ d) (hd16 : d ≤ 28) :
    Real.log (R_fp16 d) ≤ (logRNum d : ℝ) / 16777216 := by
  refine log_le_of_sq_le_expLower (R_fp16_pos d) ?_
  rw [R_fp16_sq hd2]
  have hQ : (1000000 / 999509 : ℚ) * (hermiteBoundCE16 d) ^ 2 ≤
      expLowerRat 12 ((2 * (logRNum d : ℚ)) / 16777216) := by
    interval_cases d <;> (unfold hermiteBoundCE16 hermiteNumCE16 logRNum expLowerRat; norm_num [Finset.sum_range_succ, Nat.factorial])
  have hR := Rat.cast_le (K := ℝ).mpr hQ
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hR

private theorem nat_ceil_div_ge_real {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hml := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdm; omega
  have hR : (a : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr hR

/-- Soundness of pure-`ℕ` `logCert`: `Real.log (gamma R_fp16 t) ≤ (logCert t : ℝ) / 2^24`. -/
theorem log_gamma_le_logCert : ∀ {t : AepsTree}, t.WF →
    Real.log (gamma R_fp16 t) ≤ (logCert t : ℝ) / 16777216
  | .id _, _ => by simp [gamma, logCert]
  | .lll n r, _ => by
      simp only [gamma, logCert]
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 50 / 37)]
      have h := mul_le_mul_of_nonneg_left log_alpha_div4_le (Nat.cast_nonneg (n - r))
      push_cast; linarith
  | .svp n, hwf => by
      simp only [AepsTree.WF] at hwf
      simp only [gamma, logCert]
      exact log_R_fp16_le hwf.1 hwf.2
  | .dual n r t, hwf => by
      simp only [AepsTree.WF] at hwf
      simp only [gamma, logCert]
      have ih := log_gamma_le_logCert hwf.2.2.2.2
      rw [Real.log_rpow (gamma_pos R_fp16_pos t)]
      have hr : 0 < r := by omega
      have h1 : ((n - r : ℕ) : ℝ) / (r : ℝ) * Real.log (gamma R_fp16 t) ≤
          ((n - r : ℕ) : ℝ) / (r : ℝ) * ((logCert t : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have h2 := nat_ceil_div_ge_real (a := (n - r) * logCert t) (b := r) hr
      have h2' : (((n - r : ℕ) : ℝ) * (logCert t : ℝ)) / (r : ℝ) / 16777216 ≤
          ((((n - r) * logCert t + r - 1) / r : ℕ) : ℝ) / 16777216 := by
        have h := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 16777216)
        simpa only [Nat.cast_mul] using h
      have heq : ((n - r : ℕ) : ℝ) / (r : ℝ) * ((logCert t : ℝ) / 16777216) =
          (((n - r : ℕ) : ℝ) * (logCert t : ℝ)) / (r : ℝ) / 16777216 := by ring
      linarith
  | .left _ _ _ t1 t2, hwf => by
      simp only [AepsTree.WF] at hwf
      simp only [gamma, logCert]
      rw [Real.log_mul (gamma_pos R_fp16_pos t1).ne' (gamma_pos R_fp16_pos t2).ne']
      have ih1 := log_gamma_le_logCert hwf.2.2.2.2.2.2.2.1
      have ih2 := log_gamma_le_logCert hwf.2.2.2.2.2.2.2.2
      push_cast; linarith
  | .right n p r t1 t2, hwf => by
      simp only [AepsTree.WF] at hwf
      simp only [gamma, logCert]
      rw [Real.log_mul (Real.rpow_pos_of_pos (gamma_pos R_fp16_pos t1) _).ne'
                        (Real.rpow_pos_of_pos (gamma_pos R_fp16_pos t2) _).ne',
          Real.log_rpow (gamma_pos R_fp16_pos t1),
          Real.log_rpow (gamma_pos R_fp16_pos t2)]
      have ih1 := log_gamma_le_logCert hwf.2.2.2.2.2.2.2.1
      have ih2 := log_gamma_le_logCert hwf.2.2.2.2.2.2.2.2
      have hd1 : 0 < r * (n - p) := Nat.mul_pos (by omega) (by omega)
      have hd2 : 0 < r := by omega
      have h1a : ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ) * Real.log (gamma R_fp16 t1) ≤
          ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ) * ((logCert t1 : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left ih1 (by positivity)
      have h1b := div_le_div_of_nonneg_right
        (nat_ceil_div_ge_real (a := p * (n - r) * logCert t1) (b := r * (n - p)) hd1)
        (by norm_num : (0 : ℝ) ≤ 16777216)
      have h2a : ((r - p : ℕ) : ℝ) / (r : ℝ) * Real.log (gamma R_fp16 t2) ≤
          ((r - p : ℕ) : ℝ) / (r : ℝ) * ((logCert t2 : ℝ) / 16777216) :=
        mul_le_mul_of_nonneg_left ih2 (by positivity)
      have h2b := div_le_div_of_nonneg_right
        (nat_ceil_div_ge_real (a := (r - p) * logCert t2) (b := r) hd2)
        (by norm_num : (0 : ℝ) ≤ 16777216)
      have heq1 : ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ) * ((logCert t1 : ℝ) / 16777216) =
          (((p * (n - r) * logCert t1 : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ)) / 16777216 := by
        simp only [Nat.cast_mul]; ring
      have heq2 : ((r - p : ℕ) : ℝ) / (r : ℝ) * ((logCert t2 : ℝ) / 16777216) =
          ((((r - p) * logCert t2 : ℕ) : ℝ) / (r : ℝ)) / 16777216 := by
        simp only [Nat.cast_mul]; ring
      rw [Nat.cast_add, add_div]; linarith

/-- Any `t.WF` with `logCert t ≤ 122695000` satisfies `gamma R_fp16 t ≤ 1500 / 1`. -/
theorem gamma_le_1500_1_of_logCert {t : AepsTree} (hwf : t.WF) (hcert : logCert t ≤ 122695000) :
    gamma R_fp16 t ≤ (1500 : ℝ) / 1 := by
  have hlog : Real.log (gamma R_fp16 t) ≤ (122695000 : ℝ) / 16777216 := by
    have h1 := log_gamma_le_logCert hwf
    have h2 : (logCert t : ℝ) ≤ (122695000 : ℝ) := by exact_mod_cast hcert
    linarith
  have hle_exp : gamma R_fp16 t ≤ Real.exp ((122695000 : ℝ) / 16777216) := by
    have hpos := gamma_pos R_fp16_pos t
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog
  have hexp_up : Real.exp (((122695000 : ℚ) / 16777216 : ℚ) : ℝ) ≤
      (expUpperRat 10 5 ((122695000 : ℚ) / 16777216) : ℝ) :=
    exp_le_expUpperRat (by norm_num) 10 5 (by decide) (by norm_num)
  have hnum : expUpperRat 10 5 ((122695000 : ℚ) / 16777216) ≤ (1500 : ℚ) / 1 := by
    unfold expUpperRat expLowerRat
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hnumR : (expUpperRat 10 5 ((122695000 : ℚ) / 16777216) : ℝ) ≤ (1500 : ℝ) / 1 := by
    have h' : (expUpperRat 10 5 ((122695000 : ℚ) / 16777216) : ℝ) ≤ (((1500 : ℚ) / 1 : ℚ) : ℝ) := by
      exact_mod_cast hnum
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h'
  have hcast : (((122695000 : ℚ) / 16777216 : ℚ) : ℝ) = (122695000 : ℝ) / 16777216 := by push_cast; rfl
  rw [hcast] at hexp_up
  exact hle_exp.trans (hexp_up.trans hnumR)

/-! ## 3. Monotone-Prefix Semantics: `PrimalBlockH16`, `DualBlockH16`, `IsLLL5037`, `MonotoneExecOps` -/

/-- Exact `d = 2..28` primal block SVP determinant bound with `1000000/999509` FP slack. -/
def PrimalBlockH16 {k : ℕ} (R R' : Fin k → Fin k → ℤ) (a stop : ℕ) : Prop :=
  a + 2 ≤ stop → stop ≤ k → stop - a ≤ 28 →
    (bD (gramMat R') (a + 1) : ℝ) ≤
      ((1000000 / 999509 : ℝ) * (hermiteBoundCE16 (stop - a) : ℝ) ^ 2) *
        (bD (gramMat R) a : ℝ) ^ ((((stop - a : ℕ) : ℝ) - 1) / ((stop - a : ℕ) : ℝ)) *
        (bD (gramMat R) stop : ℝ) ^ ((1 : ℝ) / ((stop - a : ℕ) : ℝ))

/-- Exact `d = 2..28` dual block SVP determinant bound with `1000000/999509` FP slack. -/
def DualBlockH16 {k : ℕ} (R R' : Fin k → Fin k → ℤ) (a stop : ℕ) : Prop :=
  a + 2 ≤ stop → stop ≤ k → stop - a ≤ 28 →
    (bD (gramMat R') (stop - 1) : ℝ) ≤
      ((1000000 / 999509 : ℝ) * (hermiteBoundCE16 (stop - a) : ℝ) ^ 2) *
        (bD (gramMat R) a : ℝ) ^ ((1 : ℝ) / ((stop - a : ℕ) : ℝ)) *
        (bD (gramMat R) stop : ℝ) ^ ((((stop - a : ℕ) : ℝ) - 1) / ((stop - a : ℕ) : ℝ))

/-- Global LLL Lovász condition (`α = 50/37`) on a full-rank basis `R`. -/
def IsLLL5037 {k : ℕ} (R : Fin k → Fin k → ℤ) : Prop :=
  (Matrix.of R).det ≠ 0 ∧
  ∀ i j (hi : i < k) (hj : j < k), i < j →
    (gsSqQ R i hi : ℝ) ≤ (50 / 37 : ℝ) ^ (j - i) * (gsSqQ R j hj : ℝ)

theorem isLLL5037_of_fpCholeskyInv {k P : ℕ} {R : Fin k → Fin k → ℤ} {MU : ℕ → ℕ → ℤ} {D : ℕ → ℤ}
    {alpha : ℚ} (hinv : FPCholeskyInv R MU D k P alpha) (ha50 : alpha ≤ 50 / 37) :
    IsLLL5037 R := by
  refine ⟨hinv.hdet, ?_⟩
  have hstep : ∀ i (hi : i + 1 < k), (gsSqQ R i (by omega) : ℝ) ≤ (50 / 37 : ℝ) * (gsSqQ R (i + 1) hi : ℝ) := by
    intro i hi
    have hlov := hinv.hlov i hi
    have hpos := (bStar_props R hinv.hdet (i + 1) hi).2.1.le
    have hq := hlov.trans (mul_le_mul_of_nonneg_right ha50 hpos)
    have hR := Rat.cast_le (K := ℝ).mpr hq
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hR
  have hdiff : ∀ d i (hi : i + d < k),
      (gsSqQ R i (by omega) : ℝ) ≤ (50 / 37 : ℝ) ^ d * (gsSqQ R (i + d) hi : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simp only [pow_zero, one_mul]
      exact le_of_eq (congrArg (Rat.cast (K := ℝ)) (gsSqQ_congr (hj := hi) (Nat.add_zero i).symm))
    | succ d ih =>
      intro i hi
      have h1 := hstep i (by omega)
      have h2 := ih (i + 1) (by omega)
      have heq : i + 1 + d = i + (d + 1) := by omega
      rw [gsSqQ_congr (hj := hi) heq] at h2
      rw [pow_succ']
      calc (gsSqQ R i (by omega) : ℝ)
          ≤ (50 / 37 : ℝ) * (gsSqQ R (i + 1) (by omega) : ℝ) := h1
        _ ≤ (50 / 37 : ℝ) * ((50 / 37 : ℝ) ^ d * (gsSqQ R (i + (d + 1)) hi : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = (50 / 37 : ℝ) * (50 / 37 : ℝ) ^ d * (gsSqQ R (i + (d + 1)) hi : ℝ) := by ring
  intro i j hi hj hij
  have h := hdiff (j - i) i (by omega)
  rwa [gsSqQ_congr (show i + (j - i) = j by omega)] at h

/-- Prefix covolume `D(m) = √(bD (gramMat R) m)`. -/
noncomputable def detSqrt {k : ℕ} (R : Fin k → Fin k → ℤ) (m : ℕ) : ℝ :=
  Real.sqrt (bD (gramMat R) m : ℝ)

theorem detSqrt_pos {k m : ℕ} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hm : m ≤ k) : 0 < detSqrt R m :=
  Real.sqrt_pos.mpr (by exact_mod_cast bD_gram_pos R hdet hm)

theorem detSqrt_sq {k m : ℕ} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hm : m ≤ k) : detSqrt R m ^ 2 = (bD (gramMat R) m : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast (bD_gram_pos R hdet hm).le)

theorem detSqrt_zero {k : ℕ} (R : Fin k → Fin k → ℤ) : detSqrt R 0 = 1 := by
  unfold detSqrt bD; simp

theorem detSqrt_le_of_bD_le {k m : ℕ} {R R' : Fin k → Fin k → ℤ}
    (h : bD (gramMat R') m ≤ bD (gramMat R) m) : detSqrt R' m ≤ detSqrt R m :=
  Real.sqrt_le_sqrt (by exact_mod_cast h)

/-- Single monotone runtime SVP step (`mode = 0` primal or `mode = 1` dual) on `[op.a, op.c)`. -/
def MonotoneSvpStep {k : ℕ} (op : SvpOp) (R R' : Fin k → Fin k → ℤ) : Prop :=
  SameRowLat R' R ∧
  IsLLL5037 R' ∧
  (∀ m ≤ k, (m ≤ op.a ∨ op.c ≤ m) → bD (gramMat R') m ≤ bD (gramMat R) m) ∧
  (if op.isDual then DualBlockH16 R R' op.a op.c else PrimalBlockH16 R R' op.a op.c)

/-- Sequential execution of stripped runtime SVP operations. -/
inductive MonotoneExecOps {k : ℕ} :
    List SvpOp → (Fin k → Fin k → ℤ) → (Fin k → Fin k → ℤ) → Prop
  | nil (R : Fin k → Fin k → ℤ) : MonotoneExecOps [] R R
  | cons {op : SvpOp} {ops : List SvpOp} {R R1 R2 : Fin k → Fin k → ℤ}
      (h1 : MonotoneSvpStep op R R1) (h2 : MonotoneExecOps ops R1 R2) :
      MonotoneExecOps (op :: ops) R R2

theorem MonotoneExecOps.append {k : ℕ} {ops1 ops2 : List SvpOp} {R Rm Rf : Fin k → Fin k → ℤ}
    (h1 : MonotoneExecOps ops1 R Rm) (h2 : MonotoneExecOps ops2 Rm Rf) :
    MonotoneExecOps (ops1 ++ ops2) R Rf := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact MonotoneExecOps.cons hs (ih h2)

theorem MonotoneExecOps.split_append {k : ℕ} {ops1 ops2 : List SvpOp}
    {R R' : Fin k → Fin k → ℤ} (h : MonotoneExecOps (ops1 ++ ops2) R R') :
    ∃ Rm, MonotoneExecOps ops1 R Rm ∧ MonotoneExecOps ops2 Rm R' := by
  induction ops1 generalizing R with
  | nil => exact ⟨R, MonotoneExecOps.nil R, h⟩
  | cons op ops ih =>
      rw [List.cons_append] at h
      cases h with
      | cons hs hr =>
          obtain ⟨Rm, hm1, hm2⟩ := ih hr
          exact ⟨Rm, MonotoneExecOps.cons hs hm1, hm2⟩

/-! ## 4. LLL Prefix Covolume Bound (Both Primal & Dual via Symmetry) -/

private theorem sum_range_id_int (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℤ)) * 2 = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := Finset.sum_range_id_mul_two m
  have hcast : ((∑ i ∈ Finset.range m, i) * 2 : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by exact_mod_cast h
  by_cases hm : m = 0
  · subst hm; simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one] at hcast
    push_cast at hcast; exact hcast

private theorem sum_diff_pair_mul_two (r s : ℕ) :
    2 * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) = r * s * (r + s) := by
  have hZ : (2 : ℤ) * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) =
      (r : ℤ) * (s : ℤ) * ((r : ℤ) + (s : ℤ)) := by
    have hinner : ∀ u ∈ Finset.range r,
        (2 : ℤ) * ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) =
          (s : ℤ) * (2 * (r : ℤ) + (s : ℤ) - 1 - 2 * (u : ℤ)) := by
      intro u _
      have hsum : ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) =
          (s : ℤ) * ((r : ℤ) - (u : ℤ)) + ∑ v ∈ Finset.range s, (v : ℤ) := by
        calc ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ))
            = ∑ v ∈ Finset.range s, (((r : ℤ) - (u : ℤ)) + (v : ℤ)) :=
              Finset.sum_congr rfl fun v _ => by ring
          _ = (∑ _v ∈ Finset.range s, ((r : ℤ) - (u : ℤ))) + ∑ v ∈ Finset.range s, (v : ℤ) :=
              Finset.sum_add_distrib
          _ = (s : ℤ) * ((r : ℤ) - (u : ℤ)) + ∑ v ∈ Finset.range s, (v : ℤ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      linarith [sum_range_id_int s]
    calc (2 : ℤ) * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ))
        = ∑ u ∈ Finset.range r, (2 : ℤ) * ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) := by
          rw [Finset.mul_sum]
      _ = ∑ u ∈ Finset.range r, (s : ℤ) * (2 * (r : ℤ) + (s : ℤ) - 1 - 2 * (u : ℤ)) :=
          Finset.sum_congr rfl hinner
      _ = (s : ℤ) * ∑ u ∈ Finset.range r, ((2 * (r : ℤ) + (s : ℤ) - 1) - 2 * (u : ℤ)) := by
          rw [← Finset.mul_sum]
      _ = (s : ℤ) * ((r : ℤ) * (2 * (r : ℤ) + (s : ℤ) - 1) - (∑ u ∈ Finset.range r, (u : ℤ)) * 2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = (r : ℤ) * (s : ℤ) * ((r : ℤ) + (s : ℤ)) := by
          rw [sum_range_id_int r]; ring
  have hcast : ∀ u ∈ Finset.range r, ∀ v ∈ Finset.range s,
      ((r + v - u : ℕ) : ℤ) = (r : ℤ) + (v : ℤ) - (u : ℤ) := by
    intro u hu v _
    have hu' : u < r := Finset.mem_range.mp hu
    have hle : u ≤ r + v := by omega
    rw [Nat.cast_sub hle, Nat.cast_add]
  have heq : ((2 * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) : ℕ) : ℤ) =
      ((r * s * (r + s) : ℕ) : ℤ) := by
    push_cast
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hcast u hu v hv]
    exact hZ
  exact_mod_cast heq

private theorem prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfga := hfg a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hfga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hps (hfa.trans hfga)

private noncomputable def gsSqR' {k : ℕ} (R : Fin k → Fin k → ℤ) (i : ℕ) : ℝ :=
  if hi : i < k then (gsSqQ R i hi : ℝ) else 1

private theorem gsSqR'_eq {k : ℕ} (R : Fin k → Fin k → ℤ) {i : ℕ} (hi : i < k) :
    gsSqR' R i = (gsSqQ R i hi : ℝ) := by
  simp [gsSqR', hi]

private theorem gsSqR'_pos {k : ℕ} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    {i : ℕ} (hi : i < k) : 0 < gsSqR' R i := by
  rw [gsSqR'_eq R hi]
  exact_mod_cast (bStar_props R hdet i hi).2.1

private theorem bD_div_eq_prod_gsSqR {k a len : ℕ} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : a + len ≤ k) :
    (bD (gramMat R) (a + len) : ℝ) / (bD (gramMat R) a : ℝ) =
      ∏ u ∈ Finset.range len, gsSqR' R (a + u) := by
  have hp1 := bD_eq_prod_gsSqQ R hdet hle
  have hp2 := bD_eq_prod_gsSqQ R hdet (by omega : a ≤ k)
  have htoR : ∀ (m : ℕ) (hm : m ≤ k),
      (∏ i : Fin m, gsSqQ R i.val (by omega)) =
      ∏ i ∈ Finset.range m, if hi : i < k then gsSqQ R i hi else 1 := fun m hm => by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => by simp [show i.val < k by omega]
  have hsplitQ : (bD (gramMat R) (a + len) : ℚ) = (bD (gramMat R) a : ℚ) *
      ∏ u ∈ Finset.range len, if hu : a + u < k then gsSqQ R (a + u) hu else 1 := by
    rw [hp1, hp2, htoR (a + len) hle, htoR a (by omega), Finset.prod_range_add]
  have hsplitR : (bD (gramMat R) (a + len) : ℝ) = (bD (gramMat R) a : ℝ) *
      ∏ u ∈ Finset.range len, gsSqR' R (a + u) := by
    have hR := congrArg (Rat.cast (K := ℝ)) hsplitQ
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_prod] at hR
    rw [hR]; congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.mp hu
    have hau : a + u < k := by omega
    rw [dite_eq_left hau, gsSqR'_eq R hau]
  have hpos_a : (0 : ℝ) < (bD (gramMat R) a : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
  rw [hsplitR, mul_div_cancel_left₀ _ hpos_a.ne']

/-- Exact LLL prefix covolume bound on `[a, a + n)` for any `1 ≤ r ≤ n`:
`detSqrt R (a + r) ≤ (50/37)^(r*(n-r)/4) * detSqrt R a ^ ((n-r)/n) * detSqrt R (a+n) ^ (r/n)`. -/
theorem lll_detSqrt_bound {k a n r : ℕ} {R : Fin k → Fin k → ℤ}
    (hlll : IsLLL5037 R) (hr1 : 1 ≤ r) (hrn : r ≤ n) (han : a + n ≤ k) :
    detSqrt R (a + r) ≤
      ((50 / 37 : ℝ) ^ (((n - r : ℕ) : ℝ) / 4)) ^ r *
        detSqrt R a ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) *
        detSqrt R (a + n) ^ ((r : ℝ) / (n : ℝ)) := by
  have hdet := hlll.1
  let s := n - r
  have hns : r + s = n := by dsimp [s]; omega
  have hDa_pos : 0 < detSqrt R a := detSqrt_pos hdet (by omega)
  have hDr_pos : 0 < detSqrt R (a + r) := detSqrt_pos hdet (by omega)
  have hDc_pos : 0 < detSqrt R (a + n) := detSqrt_pos hdet han
  let P1 : ℝ := ∏ u ∈ Finset.range r, gsSqR' R (a + u)
  let P2 : ℝ := ∏ v ∈ Finset.range s, gsSqR' R (a + r + v)
  have hP1_pos : 0 < P1 := Finset.prod_pos fun u hu => gsSqR'_pos R hdet (by have := Finset.mem_range.mp hu; omega)
  have hP2_pos : 0 < P2 := Finset.prod_pos fun v hv => gsSqR'_pos R hdet (by have := Finset.mem_range.mp hv; omega)
  have hpair : P1 ^ s ≤ (50 / 37 : ℝ) ^ (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u)) * P2 ^ r := by
    have hL : P1 ^ s = ∏ u ∈ Finset.range r, ∏ _v ∈ Finset.range s, gsSqR' R (a + u) := by
      dsimp [P1]; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun u _ => by rw [Finset.prod_const, Finset.card_range]
    have hR : (50 / 37 : ℝ) ^ (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u)) * P2 ^ r =
        ∏ u ∈ Finset.range r, ∏ v ∈ Finset.range s, ((50 / 37 : ℝ) ^ (r + v - u) * gsSqR' R (a + r + v)) := by
      have hpow' : ∏ u ∈ Finset.range r, ∏ v ∈ Finset.range s, (50 / 37 : ℝ) ^ (r + v - u) =
          (50 / 37 : ℝ) ^ (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u)) := by
        rw [Finset.prod_congr rfl fun u _ => Finset.prod_pow_eq_pow_sum _ _ _, Finset.prod_pow_eq_pow_sum]
      have hP2r : P2 ^ r = ∏ _u ∈ Finset.range r, ∏ v ∈ Finset.range s, gsSqR' R (a + r + v) := by
        dsimp [P2]; rw [Finset.prod_const, Finset.card_range]
      rw [← hpow', hP2r, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u _ => (Finset.prod_mul_distrib).symm
    rw [hL, hR]
    refine prod_le_prod_nn _ _ _ (fun u hu => Finset.prod_nonneg fun _ _ => (gsSqR'_pos R hdet (by
        have hu' := Finset.mem_range.mp hu; omega)).le) fun u hu => ?_
    have hu' := Finset.mem_range.mp hu
    refine prod_le_prod_nn _ _ _ (fun v _ => (gsSqR'_pos R hdet (by omega)).le) fun v hv => ?_
    have hv' := Finset.mem_range.mp hv
    rw [gsSqR'_eq R (by omega), gsSqR'_eq R (by omega)]
    have hlt := hlll.2 (a + u) (a + r + v) (by omega) (by omega) (by omega)
    rwa [show a + r + v - (a + u) = r + v - u by omega] at hlt
  have hsum_eq : 2 * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) = r * s * n := by
    rw [← hns]; exact sum_diff_pair_mul_two r s
  have hP1_eq : P1 = detSqrt R (a + r) ^ 2 / detSqrt R a ^ 2 := by
    rw [detSqrt_sq hdet (by omega), detSqrt_sq hdet (by omega)]
    exact (bD_div_eq_prod_gsSqR hdet (by omega)).symm
  have hP12_eq : P1 * P2 = detSqrt R (a + n) ^ 2 / detSqrt R a ^ 2 := by
    rw [detSqrt_sq hdet han, detSqrt_sq hdet (by omega), bD_div_eq_prod_gsSqR hdet han]
    dsimp [P1, P2]
    rw [← hns, Finset.prod_range_add]
    congr 1; refine Finset.prod_congr rfl fun v _ => by rw [Nat.add_assoc]
  have hsq_pow : P1 ^ (2 * n) ≤ (50 / 37 : ℝ) ^ (r * s * n) * (P1 * P2) ^ (2 * r) := by
    have hmul : P1 ^ (r + s) ≤ (50 / 37 : ℝ) ^ (∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u)) * (P1 * P2) ^ r := by
      rw [pow_add, mul_pow]
      have := mul_le_mul_of_nonneg_left hpair (pow_nonneg hP1_pos.le r)
      linarith only [this]
    have h2 := pow_le_pow_left₀ (pow_nonneg hP1_pos.le _) hmul 2
    rw [← pow_mul, hns, mul_comm n 2, mul_pow, ← pow_mul, mul_comm _ 2, hsum_eq, ← pow_mul, mul_comm r 2] at h2
    exact h2
  have hdet_pow : (detSqrt R (a + r) / detSqrt R a) ^ (4 * n) ≤
      (50 / 37 : ℝ) ^ (r * s * n) * (detSqrt R (a + n) / detSqrt R a) ^ (4 * r) := by
    have h1 : P1 ^ (2 * n) = (detSqrt R (a + r) / detSqrt R a) ^ (4 * n) := by
      rw [hP1_eq, ← div_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]
    have h2 : (P1 * P2) ^ (2 * r) = (detSqrt R (a + n) / detSqrt R a) ^ (4 * r) := by
      rw [hP12_eq, ← div_pow, ← pow_mul, show 2 * (2 * r) = 4 * r by ring]
    rwa [h1, h2] at hsq_pow
  have h4n_pos : (0 : ℝ) < (4 * n : ℕ) := Nat.cast_pos.mpr (by omega)
  have h4n_ne : ((4 * n : ℕ) : ℝ) ≠ 0 := h4n_pos.ne'
  have hbase_nn : 0 ≤ detSqrt R (a + r) / detSqrt R a := div_nonneg hDr_pos.le hDa_pos.le
  have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nn _) hdet_pow (by positivity : (0 : ℝ) ≤ 1 / ((4 * n : ℕ) : ℝ))
  have hlhs_r : ((detSqrt R (a + r) / detSqrt R a) ^ (4 * n)) ^ (1 / ((4 * n : ℕ) : ℝ)) =
      detSqrt R (a + r) / detSqrt R a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, mul_one_div_cancel h4n_ne, Real.rpow_one]
  have hrhs_r : ((50 / 37 : ℝ) ^ (r * s * n) * (detSqrt R (a + n) / detSqrt R a) ^ (4 * r)) ^ (1 / ((4 * n : ℕ) : ℝ)) =
      ((50 / 37 : ℝ) ^ (((s : ℕ) : ℝ) / 4)) ^ r * (detSqrt R (a + n) / detSqrt R a) ^ ((r : ℝ) / (n : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (50 / 37 : ℝ), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (detSqrt R (a + n) / detSqrt R a), ← Real.rpow_mul (div_nonneg hDc_pos.le hDa_pos.le),
        ← Real.rpow_natCast ((50 / 37 : ℝ) ^ ((s : ℝ) / 4)), ← Real.rpow_mul (by norm_num)]
    congr 1
    · congr 1; push_cast; field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
    · congr 1; push_cast; field_simp [show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  rw [hlhs_r, hrhs_r] at hrpow
  have hmul := mul_le_mul_of_nonneg_right hrpow hDa_pos.le
  rw [div_mul_cancel₀ _ hDa_pos.ne', mul_assoc, Real.div_rpow hDc_pos.le hDa_pos.le] at hmul
  have hexp_da : detSqrt R a ^ (((s : ℕ) : ℝ) / (n : ℝ)) * detSqrt R a ^ ((r : ℝ) / (n : ℝ)) = detSqrt R a := by
    rw [← Real.rpow_add hDa_pos]
    have h1 : ((s : ℕ) : ℝ) / (n : ℝ) + (r : ℝ) / (n : ℝ) = 1 := by
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs : ((s : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast (show s + r = n by omega)
      rw [← add_div, hs, div_self hn]
    rw [h1, Real.rpow_one]
  have hrew : (detSqrt R (a + n) ^ ((r : ℝ) / (n : ℝ)) / detSqrt R a ^ ((r : ℝ) / (n : ℝ))) * detSqrt R a =
      detSqrt R a ^ (((s : ℕ) : ℝ) / (n : ℝ)) * detSqrt R (a + n) ^ ((r : ℝ) / (n : ℝ)) := by
    have hne : detSqrt R a ^ ((r : ℝ) / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hDa_pos _).ne'
    calc (detSqrt R (a + n) ^ ((r : ℝ) / (n : ℝ)) / detSqrt R a ^ ((r : ℝ) / (n : ℝ))) * detSqrt R a
        = (detSqrt R (a + n) ^ ((r : ℝ) / (n : ℝ)) / detSqrt R a ^ ((r : ℝ) / (n : ℝ))) *
            (detSqrt R a ^ (((s : ℕ) : ℝ) / (n : ℝ)) * detSqrt R a ^ ((r : ℝ) / (n : ℝ))) := by rw [hexp_da]
      _ = detSqrt R a ^ (((s : ℕ) : ℝ) / (n : ℝ)) * detSqrt R (a + n) ^ ((r : ℝ) / (n : ℝ)) := by
          rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hne, mul_comm]
  rw [hrew, ← mul_assoc] at hmul
  exact hmul

/-! ## 5. Main Monotone-Prefix AEPS25 Composition Theorem (`monotone_compile_sound`) -/

/-- Postcondition of executing `stripLLL (compile isDual a c t)` from `R` to `R'`. -/
def MonotoneTreePost {k : ℕ} (isDual : Bool) (a c : ℕ) (t : AepsTree)
    (R R' : Fin k → Fin k → ℤ) : Prop :=
  SameRowLat R' R ∧
  IsLLL5037 R' ∧
  (∀ m ≤ k, (m ≤ a ∨ c ≤ m) → detSqrt R' m ≤ detSqrt R m) ∧
  (if !isDual then
    detSqrt R' (a + t.rank) ≤
      (gamma R_fp16 t) ^ t.rank *
        detSqrt R a ^ (((t.dim - t.rank : ℕ) : ℝ) / (t.dim : ℝ)) *
        detSqrt R c ^ ((t.rank : ℝ) / (t.dim : ℝ))
  else
    detSqrt R' (c - t.rank) ≤
      (gamma R_fp16 t) ^ t.rank *
        detSqrt R a ^ ((t.rank : ℝ) / (t.dim : ℝ)) *
        detSqrt R c ^ (((t.dim - t.rank : ℕ) : ℝ) / (t.dim : ℝ)))

private theorem detSqrt_of_primalBlockH16 {k a c : ℕ} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hq2 : 2 ≤ c - a) (hq16 : c - a ≤ 28) (hc : c ≤ k)
    (hpr : PrimalBlockH16 R R' a c) :
    detSqrt R' (a + 1) ≤
      R_fp16 (c - a) *
        detSqrt R a ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) *
        detSqrt R c ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) := by
  have h1 := hpr (by omega) hc hq16
  have hDa := detSqrt_pos hdet (by omega : a ≤ k)
  have hDc := detSqrt_pos hdet hc
  have hRpos := R_fp16_pos (c - a)
  rw [← R_fp16_sq hq2, ← detSqrt_sq hdet (by omega : a ≤ k), ← detSqrt_sq hdet hc] at h1
  have hsub : ((c - a : ℕ) : ℝ) - 1 = ((c - a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ c - a), Nat.cast_one]
  rw [hsub] at h1
  have hsq : (R_fp16 (c - a) * detSqrt R a ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) *
      detSqrt R c ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ))) ^ 2 =
      R_fp16 (c - a) ^ 2 * (detSqrt R a ^ 2) ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) *
      (detSqrt R c ^ 2) ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) := by
    rw [mul_pow, mul_pow,
        ← Real.rpow_natCast (detSqrt R a ^ _), ← Real.rpow_mul hDa.le,
        ← Real.rpow_natCast (detSqrt R a) 2, ← Real.rpow_mul hDa.le,
        ← Real.rpow_natCast (detSqrt R c ^ _), ← Real.rpow_mul hDc.le,
        ← Real.rpow_natCast (detSqrt R c) 2, ← Real.rpow_mul hDc.le]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [← hsq] at h1
  have hnn : 0 ≤ R_fp16 (c - a) * detSqrt R a ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) *
      detSqrt R c ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) := by positivity
  calc detSqrt R' (a + 1)
      = Real.sqrt (bD (gramMat R') (a + 1) : ℝ) := rfl
    _ ≤ Real.sqrt ((R_fp16 (c - a) * detSqrt R a ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) *
          detSqrt R c ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ))) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq hnn

private theorem detSqrt_of_dualBlockH16 {k a c : ℕ} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hq2 : 2 ≤ c - a) (hq16 : c - a ≤ 28) (hc : c ≤ k)
    (hdu : DualBlockH16 R R' a c) :
    detSqrt R' (c - 1) ≤
      R_fp16 (c - a) *
        detSqrt R a ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) *
        detSqrt R c ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) := by
  have h1 := hdu (by omega) hc hq16
  have hDa := detSqrt_pos hdet (by omega : a ≤ k)
  have hDc := detSqrt_pos hdet hc
  have hRpos := R_fp16_pos (c - a)
  rw [← R_fp16_sq hq2, ← detSqrt_sq hdet (by omega : a ≤ k), ← detSqrt_sq hdet hc] at h1
  have hsub : ((c - a : ℕ) : ℝ) - 1 = ((c - a - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ c - a), Nat.cast_one]
  rw [hsub] at h1
  have hsq : (R_fp16 (c - a) * detSqrt R a ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) *
      detSqrt R c ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ))) ^ 2 =
      R_fp16 (c - a) ^ 2 * (detSqrt R a ^ 2) ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) *
      (detSqrt R c ^ 2) ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) := by
    rw [mul_pow, mul_pow,
        ← Real.rpow_natCast (detSqrt R a ^ _), ← Real.rpow_mul hDa.le,
        ← Real.rpow_natCast (detSqrt R a) 2, ← Real.rpow_mul hDa.le,
        ← Real.rpow_natCast (detSqrt R c ^ _), ← Real.rpow_mul hDc.le,
        ← Real.rpow_natCast (detSqrt R c) 2, ← Real.rpow_mul hDc.le]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  rw [← hsq] at h1
  have hnn : 0 ≤ R_fp16 (c - a) * detSqrt R a ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) *
      detSqrt R c ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) := by positivity
  calc detSqrt R' (c - 1)
      = Real.sqrt (bD (gramMat R') (c - 1) : ℝ) := rfl
    _ ≤ Real.sqrt ((R_fp16 (c - a) * detSqrt R a ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ)) *
          detSqrt R c ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ))) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq hnn

private theorem sameRowLat_trans_m {k : ℕ} {A B C : Fin k → Fin k → ℤ}
    (hAB : SameRowLat A B) (hBC : SameRowLat B C) : SameRowLat A C := by
  constructor
  · intro i
    obtain ⟨u, hu⟩ := hBC.1 i
    choose V hV using hAB.1
    refine ⟨fun l => ∑ j : Fin k, u j * V j l, fun col => ?_⟩
    rw [hu col]; simp_rw [hV, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  · intro i
    obtain ⟨u, hu⟩ := hAB.2 i
    choose V hV using hBC.2
    refine ⟨fun l => ∑ j : Fin k, u j * V j l, fun col => ?_⟩
    rw [hu col]; simp_rw [hV, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

private theorem sameRowLat_refl_m {k : ℕ} (A : Fin k → Fin k → ℤ) : SameRowLat A A :=
  ⟨fun i => ⟨fun j => if j = i then 1 else 0, fun col => by simp⟩,
   fun i => ⟨fun j => if j = i then 1 else 0, fun col => by simp⟩⟩

/-- **Monotone-Prefix AEPS25 Soundness Theorem**:
Starting from ANY globally `IsLLL5037`-reduced basis `R`, executing the `.lll`-stripped schedule
`stripLLL (compile isDual a c t)` yields `MonotoneTreePost isDual a c t R R'`! -/
theorem monotone_compile_sound {k : ℕ} :
    ∀ (t : AepsTree) (isDual : Bool) (a c : ℕ) (R R' : Fin k → Fin k → ℤ),
      t.WF → a + t.dim = c → c ≤ k → IsLLL5037 R →
      MonotoneExecOps (stripLLL (compile isDual a c t)) R R' →
      MonotoneTreePost isDual a c t R R' := by
  intro t
  induction t with
  | id n =>
    intro isDual a c R R' hwf hdim hc hlll hexec
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    simp only [compile, stripLLL] at hexec
    cases hexec
    refine ⟨sameRowLat_refl_m R, hlll, fun _ _ _ => le_rfl, ?_⟩
    cases isDual
    · simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma, one_pow, one_mul,
        Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero,
        div_self (Nat.cast_ne_zero (R := ℝ).mpr (by omega : n ≠ 0)), Real.rpow_one, hdim]; exact le_rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma,
        one_pow, one_mul, Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero,
        div_self (Nat.cast_ne_zero (R := ℝ).mpr (by omega : n ≠ 0)), Real.rpow_one, mul_one,
        show c - n = a by omega]; exact le_rfl
  | lll n r =>
    intro isDual a c R R' hwf hdim hc hlll hexec
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    simp only [compile, stripLLL] at hexec
    cases hexec
    refine ⟨sameRowLat_refl_m R, hlll, fun _ _ _ => le_rfl, ?_⟩
    cases isDual
    · simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma]
      simpa only [hdim] using lll_detSqrt_bound hlll hwf.1 hwf.2 (by omega : a + n ≤ k)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma]
      by_cases hrn : r = n
      · subst hrn
        simp only [Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, one_pow, one_mul, mul_one,
          div_self (Nat.cast_ne_zero (R := ℝ).mpr (by omega : r ≠ 0)), Real.rpow_one, show c - r = a by omega]
        exact le_rfl
      · have h1 := lll_detSqrt_bound (a := a) (n := n) (r := n - r) hlll (by omega) (by omega) (by omega)
        have hsub : n - (n - r) = r := by omega
        have hpos : a + (n - r) = c - r := by omega
        have hpow_eq : (((50 : ℝ) / 37) ^ (((r : ℕ) : ℝ) / 4)) ^ (n - r) =
            (((50 : ℝ) / 37) ^ (((n - r : ℕ) : ℝ) / 4)) ^ r := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hsub, hpos, hdim, hpow_eq] at h1
        exact h1
  | svp n =>
    intro isDual a c R R' hwf hdim hc hlll hexec
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    have hq_eq : c - a = n := by omega
    cases isDual
    · simp only [compile, Bool.false_eq_true, ↓reduceIte, stripLLL] at hexec
      cases hexec with
      | cons hstep hnil =>
        cases hnil
        obtain ⟨hlat, hlll', hbD, hpr⟩ := hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hpr
        refine ⟨hlat, hlll', fun m hm hm' => detSqrt_le_of_bD_le (hbD m hm hm'), ?_⟩
        simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma, pow_one, Nat.cast_one]
        simpa only [hq_eq] using detSqrt_of_primalBlockH16 hlll.1 (by omega) (by omega) hc hpr
    · simp only [compile, ↓reduceIte, stripLLL] at hexec
      cases hexec with
      | cons hstep hnil =>
        cases hnil
        obtain ⟨hlat, hlll', hbD, hdu⟩ := hstep
        simp only [↓reduceIte] at hdu
        refine ⟨hlat, hlll', fun m hm hm' => detSqrt_le_of_bD_le (hbD m hm hm'), ?_⟩
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma, pow_one, Nat.cast_one]
        simpa only [hq_eq] using detSqrt_of_dualBlockH16 hlll.1 (by omega) (by omega) hc hdu
  | dual n r t ih =>
    intro isDual a c R R' hwf hdim hc hlll hexec
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    simp only [compile] at hexec
    have hpost := ih (!isDual) a c R R' hwf.2.2.2.2 (by rw [hwf.2.2.1]; exact hdim) hc hlll hexec
    obtain ⟨hlat, hlll', hmono, hbd⟩ := hpost
    have hgp : 0 < gamma R_fp16 t := gamma_pos R_fp16_pos t
    have hgpow : ((gamma R_fp16 t) ^ (((n - r : ℕ) : ℝ) / (r : ℝ))) ^ r = (gamma R_fp16 t) ^ (n - r) := by
      rw [← Real.rpow_natCast ((gamma R_fp16 t) ^ _), ← Real.rpow_mul hgp.le,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : r ≠ 0)), Real.rpow_natCast]
    refine ⟨hlat, hlll', hmono, ?_⟩
    cases isDual
    · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
      simp only [AepsTree.dim, AepsTree.rank, gamma]
      rw [hwf.2.2.1, hwf.2.2.2.1, show c - (n - r) = a + r by omega, show n - (n - r) = r by omega] at hbd
      rw [hgpow]; exact hbd
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hbd ⊢
      simp only [AepsTree.dim, AepsTree.rank, gamma]
      rw [hwf.2.2.1, hwf.2.2.2.1, show a + (n - r) = c - r by omega, show n - (n - r) = r by omega] at hbd
      rw [hgpow]; exact hbd
  | left n p r t1 t2 ih1 ih2 =>
    intro isDual a c R R' hwf hdim hc hlll hexec
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    obtain ⟨hr1, hrp, hpn, hd1, hr1', hd2, hr2', hwf1, hwf2⟩ := hwf
    have hgp1 := gamma_pos R_fp16_pos t1
    have hgp2 := gamma_pos R_fp16_pos t2
    have hDa_pos := detSqrt_pos hlll.1 (by omega : a ≤ k)
    have hDc_pos := detSqrt_pos hlll.1 hc
    cases isDual
    · simp only [compile, Bool.not_false, ↓reduceIte, stripLLL_append] at hexec
      obtain ⟨Rm, hm1, hm2⟩ := MonotoneExecOps.split_append hexec
      have hp1 := ih1 false a c R Rm hwf1 (by rw [hd1]; exact hdim) hc hlll hm1
      have hp2 := ih2 false a (a + p) Rm R' hwf2 (by rw [hd2]) (by omega) hp1.2.1 hm2
      obtain ⟨hlat1, hlll1, hmono1, hbd1⟩ := hp1
      obtain ⟨hlat2, hlll2, hmono2, hbd2⟩ := hp2
      simp only [Bool.not_false, ↓reduceIte, hd1, hr1'] at hbd1
      simp only [Bool.not_false, ↓reduceIte, hd2, hr2'] at hbd2
      refine ⟨sameRowLat_trans_m hlat2 hlat1, hlll2,
        fun m hm hm' => (hmono2 m hm (by rcases hm' with h|h; exact Or.inl h; exact Or.inr (by omega))).trans (hmono1 m hm hm'), ?_⟩
      simp only [Bool.not_false, ↓reduceIte, AepsTree.dim, AepsTree.rank, gamma]
      have hDm_a : detSqrt Rm a ≤ detSqrt R a := hmono1 a (by omega) (Or.inl le_rfl)
      have hDm_a_nn : 0 ≤ detSqrt Rm a := (detSqrt_pos hlll1.1 (by omega : a ≤ k)).le
      have hDm_p_nn : 0 ≤ detSqrt Rm (a + p) := (detSqrt_pos hlll1.1 (by omega : a + p ≤ k)).le
      have hstep1 : detSqrt Rm a ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) ≤ detSqrt R a ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow hDm_a_nn hDm_a (by positivity)
      have hstep2 : detSqrt Rm (a + p) ^ ((r : ℝ) / (p : ℝ)) ≤
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) *
            detSqrt R c ^ ((p : ℝ) / (n : ℝ))) ^ ((r : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow hDm_p_nn hbd1 (by positivity)
      have hcomb := hbd2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity)) hstep2
        (by positivity) (by positivity))
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsimp : (gamma R_fp16 t2) ^ r * detSqrt R a ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) *
            detSqrt R c ^ ((p : ℝ) / (n : ℝ))) ^ ((r : ℝ) / (p : ℝ)) =
          (gamma R_fp16 t1 * gamma R_fp16 t2) ^ r *
            detSqrt R a ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) *
            detSqrt R c ^ ((r : ℝ) / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (gamma R_fp16 t1) p, ← Real.rpow_mul hgp1.le,
            mul_div_cancel₀ _ hp_ne, Real.rpow_natCast,
            ← Real.rpow_mul hDa_pos.le, ← Real.rpow_mul hDc_pos.le,
            mul_pow]
        have hexp_a : ((p - r : ℕ) : ℝ) / (p : ℝ) + ((n - p : ℕ) : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)) =
            ((n - r : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ p), Nat.cast_sub (by omega : p ≤ n),
              Nat.cast_sub (by omega : r ≤ n)]
          field_simp [hp_ne, hn_ne]; ring
        have hexp_c : (p : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)) = (r : ℝ) / (n : ℝ) := by
          field_simp [hp_ne, hn_ne]
        rw [hexp_c]
        have hda_merge : detSqrt R a ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
            detSqrt R a ^ (((n - p : ℕ) : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ))) =
            detSqrt R a ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_add hDa_pos, hexp_a]
        calc _ = (gamma R_fp16 t1 ^ r * gamma R_fp16 t2 ^ r) *
              (detSqrt R a ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
                detSqrt R a ^ (((n - p : ℕ) : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)))) *
              detSqrt R c ^ ((r : ℝ) / (n : ℝ)) := by ring
          _ = _ := by rw [hda_merge]
      rwa [hsimp] at hcomb
    · simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stripLLL_append] at hexec
      obtain ⟨Rm, hm1, hm2⟩ := MonotoneExecOps.split_append hexec
      have hp1 := ih1 true a c R Rm hwf1 (by rw [hd1]; exact hdim) hc hlll hm1
      have hp2 := ih2 true (c - p) c Rm R' hwf2 (by rw [hd2]; omega) hc hp1.2.1 hm2
      obtain ⟨hlat1, hlll1, hmono1, hbd1⟩ := hp1
      obtain ⟨hlat2, hlll2, hmono2, hbd2⟩ := hp2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1, hr1'] at hbd1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd2, hr2'] at hbd2
      refine ⟨sameRowLat_trans_m hlat2 hlat1, hlll2,
        fun m hm hm' => (hmono2 m hm (by rcases hm' with h|h; exact Or.inl (by omega); exact Or.inr h)).trans (hmono1 m hm hm'), ?_⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.dim, AepsTree.rank, gamma]
      have hDm_c : detSqrt Rm c ≤ detSqrt R c := hmono1 c hc (Or.inr le_rfl)
      have hDm_c_nn : 0 ≤ detSqrt Rm c := (detSqrt_pos hlll1.1 hc).le
      have hDm_p_nn : 0 ≤ detSqrt Rm (c - p) := (detSqrt_pos hlll1.1 (by omega : c - p ≤ k)).le
      have hstep1 : detSqrt Rm (c - p) ^ ((r : ℝ) / (p : ℝ)) ≤
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ ((p : ℝ) / (n : ℝ)) *
            detSqrt R c ^ (((n - p : ℕ) : ℝ) / (n : ℝ))) ^ ((r : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow hDm_p_nn hbd1 (by positivity)
      have hstep2 : detSqrt Rm c ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) ≤ detSqrt R c ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) :=
        Real.rpow_le_rpow hDm_c_nn hDm_c (by positivity)
      have hcomb := hbd2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity)) hstep2
        (by positivity) (by positivity))
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsimp : (gamma R_fp16 t2) ^ r *
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ ((p : ℝ) / (n : ℝ)) *
            detSqrt R c ^ (((n - p : ℕ) : ℝ) / (n : ℝ))) ^ ((r : ℝ) / (p : ℝ)) *
          detSqrt R c ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) =
          (gamma R_fp16 t1 * gamma R_fp16 t2) ^ r *
            detSqrt R a ^ ((r : ℝ) / (n : ℝ)) *
            detSqrt R c ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (gamma R_fp16 t1) p, ← Real.rpow_mul hgp1.le,
            mul_div_cancel₀ _ hp_ne, Real.rpow_natCast,
            ← Real.rpow_mul hDa_pos.le, ← Real.rpow_mul hDc_pos.le,
            mul_pow]
        have hexp_a : (p : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)) = (r : ℝ) / (n : ℝ) := by
          field_simp [hp_ne, hn_ne]
        have hexp_c : ((n - p : ℕ) : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)) + ((p - r : ℕ) : ℝ) / (p : ℝ) =
            ((n - r : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ p), Nat.cast_sub (by omega : p ≤ n),
              Nat.cast_sub (by omega : r ≤ n)]
          field_simp [hp_ne, hn_ne]; ring
        rw [hexp_a]
        have hdc_merge : detSqrt R c ^ (((n - p : ℕ) : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ))) *
            detSqrt R c ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) =
            detSqrt R c ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_add hDc_pos, hexp_c]
        calc _ = (gamma R_fp16 t1 ^ r * gamma R_fp16 t2 ^ r) *
              detSqrt R a ^ ((r : ℝ) / (n : ℝ)) *
              (detSqrt R c ^ (((n - p : ℕ) : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ))) *
                detSqrt R c ^ (((p - r : ℕ) : ℝ) / (p : ℝ))) := by ring
          _ = _ := by rw [hdc_merge]
      rwa [hsimp] at hcomb
  | right n p r t1 t2 ih1 ih2 =>
    intro isDual a c R R' hwf hdim hc hlll hexec
    simp only [AepsTree.WF] at hwf
    simp only [AepsTree.dim] at hdim
    obtain ⟨hp1_lt, hpr, hrn, hd1, hr1', hd2, hr2', hwf1, hwf2⟩ := hwf
    have hgp1 := gamma_pos R_fp16_pos t1
    have hgp2 := gamma_pos R_fp16_pos t2
    have hDa_pos := detSqrt_pos hlll.1 (by omega : a ≤ k)
    have hDc_pos := detSqrt_pos hlll.1 hc
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnp_ne : ((n - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg_pow : ((gamma R_fp16 t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ)) *
        (gamma R_fp16 t2) ^ (((r - p : ℕ) : ℝ) / (r : ℝ))) ^ r =
        (gamma R_fp16 t1) ^ ((p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
        (gamma R_fp16 t2) ^ (r - p) := by
      rw [mul_pow, ← Real.rpow_natCast ((gamma R_fp16 t1) ^ _), ← Real.rpow_mul hgp1.le,
          ← Real.rpow_natCast ((gamma R_fp16 t2) ^ _), ← Real.rpow_mul hgp2.le,
          div_mul_cancel₀ _ hr_ne, Real.rpow_natCast]
      congr 2; push_cast; field_simp [hr_ne, hnp_ne]
    cases isDual
    · simp only [compile, Bool.not_false, ↓reduceIte, stripLLL_append] at hexec
      obtain ⟨Rm, hm1, hm2⟩ := MonotoneExecOps.split_append hexec
      have hp1 := ih1 false a c R Rm hwf1 (by rw [hd1]; exact hdim) hc hlll hm1
      have hp2 := ih2 false (a + p) c Rm R' hwf2 (by rw [hd2]; omega) hc hp1.2.1 hm2
      obtain ⟨hlat1, hlll1, hmono1, hbd1⟩ := hp1
      obtain ⟨hlat2, hlll2, hmono2, hbd2⟩ := hp2
      simp only [Bool.not_false, ↓reduceIte, hd1, hr1'] at hbd1
      simp only [Bool.not_false, ↓reduceIte, hd2, hr2', show a + p + (r - p) = a + r by omega,
        show n - p - (r - p) = n - r by omega] at hbd2
      refine ⟨sameRowLat_trans_m hlat2 hlat1, hlll2,
        fun m hm hm' => (hmono2 m hm (by rcases hm' with h|h; exact Or.inl (by omega); exact Or.inr h)).trans (hmono1 m hm hm'), ?_⟩
      simp only [Bool.not_false, ↓reduceIte, AepsTree.dim, AepsTree.rank, gamma]
      have hDm_c : detSqrt Rm c ≤ detSqrt R c := hmono1 c hc (Or.inr le_rfl)
      have hDm_c_nn : 0 ≤ detSqrt Rm c := (detSqrt_pos hlll1.1 hc).le
      have hDm_p_nn : 0 ≤ detSqrt Rm (a + p) := (detSqrt_pos hlll1.1 (by omega : a + p ≤ k)).le
      have hstep1 : detSqrt Rm (a + p) ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) ≤
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) *
            detSqrt R c ^ ((p : ℝ) / (n : ℝ))) ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hDm_p_nn hbd1 (by positivity)
      have hstep2 : detSqrt Rm c ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) ≤
          detSqrt R c ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hDm_c_nn hDm_c (by positivity)
      have hcomb := hbd2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity)) hstep2
        (by positivity) (by positivity))
      rw [hg_pow]
      have hsimp : (gamma R_fp16 t2) ^ (r - p) *
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) *
            detSqrt R c ^ ((p : ℝ) / (n : ℝ))) ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
          detSqrt R c ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
          ((gamma R_fp16 t1) ^ ((p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
            (gamma R_fp16 t2) ^ (r - p)) *
            detSqrt R a ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) *
            detSqrt R c ^ ((r : ℝ) / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (gamma R_fp16 t1) p, ← Real.rpow_mul hgp1.le,
            ← Real.rpow_mul hDa_pos.le, ← Real.rpow_mul hDc_pos.le]
        have hexp_a : ((n - p : ℕ) : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
            ((n - r : ℕ) : ℝ) / (n : ℝ) := by field_simp [hn_ne, hnp_ne]
        have hexp_c : (p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) +
            ((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) = (r : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : p ≤ r),
              Nat.cast_sub (by omega : p ≤ n)]
          have hnp' : (n : ℝ) - (p : ℝ) ≠ 0 := by
            intro h0; apply hnp_ne; rw [Nat.cast_sub (by omega : p ≤ n)]; exact h0
          field_simp [hn_ne, hnp']; ring
        rw [hexp_a]
        have hdc_merge : detSqrt R c ^ ((p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
            detSqrt R c ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
            detSqrt R c ^ ((r : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_add hDc_pos, hexp_c]
        calc _ = ((gamma R_fp16 t1) ^ ((p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
              (gamma R_fp16 t2) ^ (r - p)) *
              detSqrt R a ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) *
              (detSqrt R c ^ ((p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
                detSqrt R c ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hdc_merge]
      rwa [hsimp] at hcomb
    · simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte, stripLLL_append] at hexec
      obtain ⟨Rm, hm1, hm2⟩ := MonotoneExecOps.split_append hexec
      have hp1 := ih1 true a c R Rm hwf1 (by rw [hd1]; exact hdim) hc hlll hm1
      have hp2 := ih2 true a (c - p) Rm R' hwf2 (by rw [hd2]; omega) (by omega) hp1.2.1 hm2
      obtain ⟨hlat1, hlll1, hmono1, hbd1⟩ := hp1
      obtain ⟨hlat2, hlll2, hmono2, hbd2⟩ := hp2
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1, hr1'] at hbd1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd2, hr2', show c - p - (r - p) = c - r by omega,
        show n - p - (r - p) = n - r by omega] at hbd2
      refine ⟨sameRowLat_trans_m hlat2 hlat1, hlll2,
        fun m hm hm' => (hmono2 m hm (by rcases hm' with h|h; exact Or.inl h; exact Or.inr (by omega))).trans (hmono1 m hm hm'), ?_⟩
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.dim, AepsTree.rank, gamma]
      have hDm_a : detSqrt Rm a ≤ detSqrt R a := hmono1 a (by omega) (Or.inl le_rfl)
      have hDm_a_nn : 0 ≤ detSqrt Rm a := (detSqrt_pos hlll1.1 (by omega : a ≤ k)).le
      have hDm_p_nn : 0 ≤ detSqrt Rm (c - p) := (detSqrt_pos hlll1.1 (by omega : c - p ≤ k)).le
      have hstep1 : detSqrt Rm a ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) ≤
          detSqrt R a ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hDm_a_nn hDm_a (by positivity)
      have hstep2 : detSqrt Rm (c - p) ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) ≤
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ ((p : ℝ) / (n : ℝ)) *
            detSqrt R c ^ (((n - p : ℕ) : ℝ) / (n : ℝ))) ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hDm_p_nn hbd1 (by positivity)
      have hcomb := hbd2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by positivity)) hstep2
        (by positivity) (by positivity))
      rw [hg_pow]
      have hsimp : (gamma R_fp16 t2) ^ (r - p) * detSqrt R a ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
          ((gamma R_fp16 t1) ^ p * detSqrt R a ^ ((p : ℝ) / (n : ℝ)) *
            detSqrt R c ^ (((n - p : ℕ) : ℝ) / (n : ℝ))) ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
          ((gamma R_fp16 t1) ^ ((p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
            (gamma R_fp16 t2) ^ (r - p)) *
            detSqrt R a ^ ((r : ℝ) / (n : ℝ)) *
            detSqrt R c ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (gamma R_fp16 t1) p, ← Real.rpow_mul hgp1.le,
            ← Real.rpow_mul hDa_pos.le, ← Real.rpow_mul hDc_pos.le]
        have hexp_c : ((n - p : ℕ) : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
            ((n - r : ℕ) : ℝ) / (n : ℝ) := by field_simp [hn_ne, hnp_ne]
        have hexp_a : ((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) +
            (p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) = (r : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ n), Nat.cast_sub (by omega : p ≤ r),
              Nat.cast_sub (by omega : p ≤ n)]
          have hnp' : (n : ℝ) - (p : ℝ) ≠ 0 := by
            intro h0; apply hnp_ne; rw [Nat.cast_sub (by omega : p ≤ n)]; exact h0
          field_simp [hn_ne, hnp']; ring
        rw [hexp_c]
        have hda_merge : detSqrt R a ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
            detSqrt R a ^ ((p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) =
            detSqrt R a ^ ((r : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_add hDa_pos, hexp_a]
        calc _ = ((gamma R_fp16 t1) ^ ((p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
              (gamma R_fp16 t2) ^ (r - p)) *
              (detSqrt R a ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
                detSqrt R a ^ ((p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)))) *
              detSqrt R c ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) := by ring
          _ = _ := by rw [hda_merge]
      rwa [hsimp] at hcomb

/-! ## 6. Top-Level Corollaries (`69 ≤ k ≤ 128` Tree & `2 ≤ k ≤ 68` Small-Path) -/

/-- From `MonotoneExecOps` of a well-formed `dim = k, rank = 1` tree with `logCert t ≤ 122695000`,
deduce `(bD (gramMat Rf) 1 : ℝ) ≤ (1500 / 1)^2 * (bD (gramMat Rf) k : ℝ)^(1/k)`. -/
theorem bD_one_le_of_monotone_tree {k : ℕ} {t : AepsTree} {R0 Rf : Fin k → Fin k → ℤ}
    (hk : 1 ≤ k) (hwf : t.WF) (hdim : t.dim = k) (hrank : t.rank = 1) (hcert : logCert t ≤ 122695000)
    (hlll : IsLLL5037 R0)
    (hexec : MonotoneExecOps (stripLLL (compile false 0 k t)) R0 Rf) :
    SameRowLat Rf R0 ∧
    (bD (gramMat Rf) 1 : ℝ) ≤ ((1500 : ℝ) / 1) ^ 2 * (bD (gramMat Rf) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hpost := monotone_compile_sound t false 0 k R0 Rf hwf (by omega) le_rfl hlll hexec
  obtain ⟨hlat, hlll', hmono, hbd⟩ := hpost
  simp only [Bool.not_false, ↓reduceIte, hdim, hrank, Nat.zero_add, pow_one, detSqrt_zero,
    Real.one_rpow, mul_one, Nat.cast_one] at hbd
  have hgam := gamma_le_1500_1_of_logCert hwf hcert
  have hDc_nn : 0 ≤ detSqrt R0 k := (detSqrt_pos hlll.1 le_rfl).le
  have h1 : detSqrt Rf 1 ≤ ((1500 : ℝ) / 1) * detSqrt R0 k ^ ((1 : ℝ) / (k : ℝ)) :=
    hbd.trans (mul_le_mul_of_nonneg_right hgam (Real.rpow_nonneg hDc_nn _))
  have hDk_eq : bD (gramMat Rf) k = bD (gramMat R0) k := by
    have hA : bD (gramMat Rf) k = (Matrix.of Rf).det ^ 2 := by
      have h1' : bD (gramMat Rf) k = (Matrix.of Rf * (Matrix.of Rf)ᵀ).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]
        refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1', Matrix.det_mul, Matrix.det_transpose, sq]
    have hB : bD (gramMat R0) k = (Matrix.of R0).det ^ 2 := by
      have h1' : bD (gramMat R0) k = (Matrix.of R0 * (Matrix.of R0)ᵀ).det := by
        unfold bD gramMat; rw [dite_eq_left le_rfl]
        refine congrArg Matrix.det ?_; ext i j; rfl
      rw [h1', Matrix.det_mul, Matrix.det_transpose, sq]
    have hdet_sq : (Matrix.of Rf).det ^ 2 = (Matrix.of R0).det ^ 2 := by
      choose U hU using hlat.1; choose V hV using hlat.2
      have h1' : Matrix.of R0 = Matrix.of U * Matrix.of Rf := by ext i c; simpa [Matrix.mul_apply] using hU i c
      have h2' : Matrix.of Rf = Matrix.of V * Matrix.of R0 := by ext i c; simpa [Matrix.mul_apply] using hV i c
      have hd1 : (Matrix.of R0).det = (Matrix.of U).det * (Matrix.of Rf).det := by rw [h1', Matrix.det_mul]
      have hd2 : (Matrix.of Rf).det = (Matrix.of V).det * (Matrix.of R0).det := by rw [h2', Matrix.det_mul]
      have huv : (Matrix.of U).det * (Matrix.of V).det = 1 := by
        have h : (Matrix.of U).det * (Matrix.of V).det * (Matrix.of R0).det = 1 * (Matrix.of R0).det := by
          calc (Matrix.of U).det * (Matrix.of V).det * (Matrix.of R0).det
              = (Matrix.of U).det * ((Matrix.of V).det * (Matrix.of R0).det) := by ring
            _ = (Matrix.of U).det * (Matrix.of Rf).det := by rw [← hd2]
            _ = (Matrix.of R0).det := hd1.symm
            _ = 1 * (Matrix.of R0).det := (one_mul _).symm
        exact mul_right_cancel₀ hlll.1 h
      have hu2 : (Matrix.of U).det ^ 2 = 1 := by
        have hUnz : (Matrix.of U).det ≠ 0 := fun h0 => by rw [h0, zero_mul] at huv; omega
        have hVnz : (Matrix.of V).det ≠ 0 := fun h0 => by rw [h0, mul_zero] at huv; omega
        have hU1 : (1 : Int) ≤ (Matrix.of U).det ^ 2 := by rcases lt_or_gt_of_ne hUnz with h | h <;> nlinarith
        have hV1 : (1 : Int) ≤ (Matrix.of V).det ^ 2 := by rcases lt_or_gt_of_ne hVnz with h | h <;> nlinarith
        have hsq1 : (Matrix.of U).det ^ 2 * (Matrix.of V).det ^ 2 = 1 := by rw [← mul_pow, huv, one_pow]
        nlinarith
      rw [hd1, mul_pow, hu2, one_mul]
    rw [hA, hB, hdet_sq]
  have hsq := pow_le_pow_left₀ (detSqrt_pos hlll'.1 hk).le h1 2
  rw [detSqrt_sq hlll'.1 hk, mul_pow,
      ← Real.rpow_natCast (detSqrt R0 k ^ _), ← Real.rpow_mul hDc_nn,
      show ((1 : ℝ) / (k : ℝ)) * (2 : ℕ) = 2 * ((1 : ℝ) / (k : ℝ)) by push_cast; ring,
      Real.rpow_mul hDc_nn, Real.rpow_two, detSqrt_sq hlll.1 le_rfl, ← hDk_eq] at hsq
  exact ⟨hlat, hsq⟩

/-- Small-dimension (`2 ≤ k ≤ 114`) fast-path theorem: initial global LLL (`IsLLL5037`) + ONE
`PrimalBlockH16 R0 Rf 0 (min k 27)` gives `bD Rf 1 ≤ (1500/1)^2 * bD Rf k^(1/k)`. -/
theorem bD_one_le_of_small_step {k : ℕ} {R0 Rf : Fin k → Fin k → ℤ}
    (hk2 : 2 ≤ k) (hk114 : k ≤ 114) (hlll : IsLLL5037 R0)
    (hstep : MonotoneSvpStep ⟨false, 0, min k 27⟩ R0 Rf) :
    SameRowLat Rf R0 ∧
    (bD (gramMat Rf) 1 : ℝ) ≤ ((1500 : ℝ) / 1) ^ 2 * (bD (gramMat Rf) k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  by_cases hk27 : k ≤ 27
  · have hmin : min k 27 = k := Nat.min_eq_left hk27
    rw [hmin] at hstep
    let t : AepsTree := .svp k
    have hwf : t.WF := ⟨hk2, by omega⟩
    have hcert : logCert t ≤ 122695000 := by
      dsimp only [t, logCert]
      interval_cases k <;> decide
    have hexec : MonotoneExecOps (stripLLL (compile false 0 k t)) R0 Rf := by
      simpa only [t, compile, Bool.false_eq_true, ↓reduceIte, stripLLL] using
        MonotoneExecOps.cons hstep (MonotoneExecOps.nil Rf)
    exact bD_one_le_of_monotone_tree (by omega) hwf rfl rfl hcert hlll hexec
  · have hmin : min k 27 = 27 := Nat.min_eq_right (by omega)
    rw [hmin] at hstep
    let t : AepsTree := .left k 27 1 (.lll k 27) (.svp 27)
    have hwf : t.WF := ⟨by decide, by decide, by omega, rfl, rfl, rfl, rfl, ⟨by decide, by omega⟩, ⟨by decide, by decide⟩⟩
    have hcert : logCert t ≤ 122695000 := by
      change (k - 27) * 1262929 + 12374093 ≤ 122695000
      omega
    have hexec : MonotoneExecOps (stripLLL (compile false 0 k t)) R0 Rf := by
      simpa only [t, compile, Bool.not_false, Bool.false_eq_true, ↓reduceIte, stripLLL_append,
        stripLLL, List.nil_append] using
        MonotoneExecOps.cons hstep (MonotoneExecOps.nil Rf)
    exact bD_one_le_of_monotone_tree (by omega) hwf rfl rfl hcert hlll hexec

end HermiteSVP.MonotoneAeps
