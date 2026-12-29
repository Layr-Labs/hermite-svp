import Submission.Common.StepLib
import Submission.Common.Mac64x128
import Submission.RandCps

/-!
# `dim-65` Klein Discrete Gaussian Sampler — Constants, Pure `ProbComp` Model & Leaf Primitives

Provides:
1. **Frozen Constants & Scratch Offsets (`dim65-spec.md §§4.2, 7`, `#118`):**
   - `LN2_FP = ⌊(ln 2) · 2^64⌋`, `INV_E_128 = ⌊2^128 / e⌋` (`INV_E_LO`, `INV_E_HI`),
   - `MAX_CYC_PER_TICK = 28`, `KLEIN_Z_BITS = 56`,
   - `KLEIN_OFF_M = 0x440000`, `KLEIN_OFF_PARAMS = 0x45C000`, `KLEIN_OFF_SAVE = 0x45D000`,
     `KLEIN_OFF_QCNT = 0x464850`, `kleinTriWords`, `kleinMIndex`, `kleinNDFixedCyc`.
2. **Exact Pure `ProbComp` Reference Models (`VCVio`):**
   - `KleinCoordParam`, `ctz24`, `kleinProposalEval`, `kleinBernKLim`,
   - `klein1DBernE`, `klein1DBernK`, `klein1DVN`, `klein1DModel`, `kleinNDCoordLoop`, `kleinNDModel`,
   - Support & tick-budget monotonicity lemmas.
3. **Relocatable RV64IM Leaf Primitives & Pure Bit-Arithmetic Proofs:**
   - `li64Code` (6 instrs, 6 cyc): materializes any `BitVec 64` without `.rodata`,
   - `qcntSubCode` (13 instrs, 13 cyc ok / 9 cyc borrow-abort): branch-free 256-bit `qcnt256Val` decrement,
   - `ctzStepCode` (4 instrs, ≤ 4 cyc): binary-search trailing-zero step (ZERO `CTZ` opcode!),
   - `mul128_shr132_arith`, `extract_zbase_cfp_arith`, `bv64_range56_iff`.

Zero `sorry`, zero `native_decide`, zero `RiscvArtifact` imports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Submission.Klein

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Rand
open OracleComp

-- =====================================================================
-- Section 1: Frozen Klein Constants & Scratch Layout Offsets
-- =====================================================================

/-- `⌊(ln 2) · 2^64⌋ = 0xb17217f7d1cf79ab`. -/
def LN2_FP : Nat := 0xb17217f7d1cf79ab

/-- Low 64 bits of `⌊2^128 / e⌋`: `0xbadec7829054f90d`. -/
def INV_E_LO : Nat := 0xbadec7829054f90d

/-- High 64 bits of `⌊2^128 / e⌋`: `0x5e2d58d8b3bcdf1a`. -/
def INV_E_HI : Nat := 0x5e2d58d8b3bcdf1a

/-- Exact 128-bit `⌊2^128 / e⌋`. -/
def INV_E_128 : Nat := INV_E_LO + INV_E_HI * 2 ^ 64

/-- Locked `B6` cycles-per-tick cap (`MAX_CYC_PER_TICK = 28`). -/
def MAX_CYC_PER_TICK : Nat := 28

/-- Runtime coordinate range guard exponent: `z_j ∈ [-2^56, 2^56)` (`⊂ [-2^58, 2^58)`). -/
def KLEIN_Z_BITS : Nat := 56

-- Locked Region B scratch offsets (`#118`, synced with `Submission/Tower/Layout.lean`):
def KLEIN_OFF_M : Nat := 0x440000
def KLEIN_OFF_PARAMS : Nat := 0x45C000
def KLEIN_OFF_SAVE : Nat := 0x45D000
def KLEIN_OFF_QCNT : Nat := 0x464850

/-- Strict upper-triangular entry count `m * (m - 1) / 2`. -/
def kleinTriWords (m : Nat) : Nat := m * (m - 1) / 2

/-- Reverse-`j` packed entry index for `0 ≤ j < i < m`: `(m-1-j)*(m-2-j)/2 + (i-j-1)`. -/
def kleinMIndex (m j i : Nat) : Nat :=
  (m - 1 - j) * (m - 2 - j) / 2 + (i - j - 1)

/-- Exact fixed (non-random-tick) cycle bound of `kleinNDCode` for dimension `m`. -/
def kleinNDFixedCyc (m : Nat) : Nat :=
  28 * kleinTriWords m + 21 * m + 100

theorem kleinNDFixedCyc_le_spec {m : Nat} (hm1 : 1 ≤ m) (hm65 : m ≤ 65) :
    kleinNDFixedCyc m ≤ 28 * kleinTriWords m + 12 * m + 1200 := by
  unfold kleinNDFixedCyc; omega

theorem kleinTriWords_mul2 (m : Nat) : 2 * kleinTriWords m = m * (m - 1) := by
  unfold kleinTriWords
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · refine ⟨(2 * t + 1) * t, ?_⟩
      rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring
  exact Nat.mul_div_cancel' heven

theorem kleinMIndex_row_start_succ {r : Nat} :
    (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
  have h1 : 2 * (r * (r - 1) / 2) = r * (r - 1) := kleinTriWords_mul2 r
  have h2 : 2 * ((r + 1) * r / 2) = (r + 1) * r := by
    have := kleinTriWords_mul2 (r + 1)
    rwa [show r + 1 - 1 = r by omega] at this
  cases r with
  | zero => decide
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at h1 ⊢
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    omega

theorem kleinMIndex_lt_tri {m j i : Nat} (hj : j < i) (hi : i < m) :
    kleinMIndex m j i < kleinTriWords m := by
  unfold kleinMIndex kleinTriWords
  set r := m - 1 - j
  have hr_lt : r < m := by omega
  have hij : i - j - 1 < r := by omega
  have hrow : r * (r - 1) / 2 + r = (r + 1) * r / 2 := by
    have h := kleinMIndex_row_start_succ (r := r)
    omega
  have hle : (r + 1) * r / 2 ≤ m * (m - 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  have heq : m - 2 - j = r - 1 := by omega
  rw [heq]; omega

-- =====================================================================
-- Section 2: Pure Functional & `ProbComp` Reference Models
-- =====================================================================

/-- Per-coordinate Klein parameters stored at `kleinParams + 32 * j`. -/
structure KleinCoordParam where
  invSig2Lo : BitVec 64
  invSig2Hi : BitVec 64
  cMaxFp : BitVec 64
  m_j : Nat
  hm_j : m_j ≤ 13

/-- Combined unsigned 128-bit `inv_sig2_fp = ⌊(π / σ_j^2) · 2^104⌋`. -/
def KleinCoordParam.invSig2 (p : KleinCoordParam) : Nat :=
  p.invSig2Lo.toNat + p.invSig2Hi.toNat * 2 ^ 64

/-- Trailing zero count of the low `n` bits of natural number `x` (returns `n` if `2^n ∣ x`). -/
def ctzNat : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 1 then 0 else 1 + ctzNat n (x / 2)

/-- Exact trailing zero count of the low 24 bits of `w : BitVec 64` (valid when `w.toNat % 2^24 ≠ 0`). -/
def ctz24 (w : BitVec 64) : Nat := ctzNat 24 w.toNat

theorem ctzNat_lt {n x : Nat} (hne : x % 2 ^ n ≠ 0) : ctzNat n x < n := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero, Nat.mod_one, ne_eq, not_true_eq_false] at hne
  | succ k ih =>
    unfold ctzNat
    by_cases h1 : x % 2 = 1
    · simp only [h1, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]
      have hne' : (x / 2) % 2 ^ k ≠ 0 := by
        intro hz
        have hdvd : 2 ^ k ∣ x / 2 := Nat.dvd_of_mod_eq_zero hz
        obtain ⟨q, hq⟩ := hdvd
        have hx : x = 2 ^ (k + 1) * q := by
          have : x % 2 = 0 := by omega
          have hx2 : x = 2 * (x / 2) := by omega
          rw [hx2, hq, Nat.pow_succ]; ring
        exact hne (by rw [hx, Nat.mul_mod_right])
      have hlt := ih hne'
      omega

theorem ctzNat_spec {n x : Nat} (hne : x % 2 ^ n ≠ 0) :
    2 ^ ctzNat n x ∣ x ∧ (x / 2 ^ ctzNat n x) % 2 = 1 := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero, Nat.mod_one, ne_eq, not_true_eq_false] at hne
  | succ k ih =>
    unfold ctzNat
    by_cases h1 : x % 2 = 1
    · simp only [h1, ↓reduceIte, Nat.pow_zero, Nat.div_one]
      exact ⟨Nat.one_dvd x, trivial⟩
    · simp only [h1, ↓reduceIte]
      have hx0 : x % 2 = 0 := by omega
      have hne' : (x / 2) % 2 ^ k ≠ 0 := by
        intro hz
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
        have hx : x = 2 ^ (k + 1) * q := by
          have hx2 : x = 2 * (x / 2) := by omega
          rw [hx2, hq, Nat.pow_succ]; ring
        exact hne (by rw [hx, Nat.mul_mod_right])
      obtain ⟨hdvd, hodd⟩ := ih hne'
      have hpow : 2 ^ (1 + ctzNat k (x / 2)) = 2 * 2 ^ ctzNat k (x / 2) := by
        rw [Nat.pow_add, Nat.pow_one]
      refine ⟨?_, ?_⟩
      · obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        have hx2 : x = 2 * (x / 2) := by omega
        calc x = 2 * (x / 2) := hx2
          _ = 2 * (2 ^ ctzNat k (x / 2) * q) := congrArg (2 * ·) hq
          _ = 2 ^ (1 + ctzNat k (x / 2)) * q := by rw [hpow]; ring
      · rw [hpow, ← Nat.div_div_eq_div_mul]
        exact hodd

theorem ctzNat_eq_of_div_pow {n k x : Nat} (hk : k ≤ n) (hdiv : x % 2 ^ k = 0) :
    ctzNat n x = k + ctzNat (n - k) (x / 2 ^ k) := by
  induction k generalizing n x with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero, Nat.pow_zero, Nat.div_one]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n' =>
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
      have hx2 : x % 2 = 0 := by
        have hx' : x = 2 * (2 ^ k * q) := by rw [hq, Nat.pow_succ]; ring
        rw [hx', Nat.mul_mod_right]
      have hne1 : ¬(x % 2 = 1) := by omega
      have hdiv' : (x / 2) % 2 ^ k = 0 := by
        have hx' : x = 2 * (2 ^ k * q) := by rw [hq, Nat.pow_succ]; ring
        have hq' : x / 2 = 2 ^ k * q := by rw [hx', Nat.mul_div_right _ (by decide)]
        rw [hq', Nat.mul_mod_right]
      have hrec := ih (n := n') (x := x / 2) (by omega) hdiv'
      conv_lhs => unfold ctzNat
      simp only [hne1, ↓reduceIte]
      rw [hrec, show n' + 1 - (k + 1) = n' - k by omega,
          show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
          ← Nat.div_div_eq_div_mul]
      omega

theorem ctzNat_eq_of_mod_ne_zero {n m x : Nat} (hm : m ≤ n) (hne : x % 2 ^ m ≠ 0) :
    ctzNat n x = ctzNat m x := by
  induction m generalizing n x with
  | zero => simp only [Nat.pow_zero, Nat.mod_one, ne_eq, not_true_eq_false] at hne
  | succ m' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      unfold ctzNat
      by_cases h1 : x % 2 = 1
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        have hne' : (x / 2) % 2 ^ m' ≠ 0 := by
          intro hz
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
          have hx2 : x = 2 * (x / 2) := by omega
          have hx : x = 2 ^ (m' + 1) * q := by rw [hx2, hq, Nat.pow_succ]; ring
          exact hne (by rw [hx, Nat.mul_mod_right])
        rw [ih (by omega) hne']

/-- Pure deterministic evaluation of one outer proposal given `w0` (with `w0 % 2^24 ≠ 0`) and `w2`. -/
structure KleinProposalResult where
  G : Nat
  y : Nat
  sBit : Bool
  zCand : Int
  dFp : Nat
  eInt : Nat
  pFrac : Nat

def kleinProposalEval (p : KleinCoordParam) (c_fp : Nat) (z_base : Int)
    (w0 w2 : BitVec 64) : KleinProposalResult :=
  let G := ctz24 w0
  let sBit := w2.toNat % 2 = 1
  let r := (w2.toNat / 2) % 2 ^ p.m_j
  let y := G * 2 ^ p.m_j + r
  let zCand : Int := if !sBit then z_base - (y : Int) else z_base + (y : Int) + 1
  let dFp := y * 2 ^ 46 + (if !sBit then c_fp else 2 ^ 46 - c_fp)
  let term1 := (dFp * dFp * p.invSig2) / 2 ^ 132
  let sumE := term1 + p.cMaxFp.toNat
  let gLn2 := G * LN2_FP
  let eFp := if sumE < gLn2 then 0 else sumE - gLn2
  { G := G, y := y, sBit := sBit, zCand := zCand, dFp := dFp,
    eInt := eFp / 2 ^ 64, pFrac := eFp % 2 ^ 64 }

/-- Exact rejection threshold for `Bern(1/k)` (`3 ≤ k < 64`): `lim = (2^64 - 1) - (2^64 - 1) % k`. -/
def kleinBernKLim (k : Nat) : Nat :=
  (2 ^ 64 - 1) - (2 ^ 64 - 1) % k

/-- Pure `ProbComp` model of `Bern(1/e)^{eInt}` with weighted-tick budget `q`.
Returns `(some true, q')` on accept, `(some false, q')` on reject, `(none, q')` on budget abort. -/
def klein1DBernE : Nat → Nat → ProbComp (Option Bool × Nat)
  | 0, q => pure (some true, q)
  | e + 1, q =>
    if q < 1 then pure (none, q)
    else do
      let uLo ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let uHi ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then
        klein1DBernE e (q - 1)
      else
        pure (some false, q - 1)

/-- Pure `ProbComp` model of `Bern(1/k)` (`3 ≤ k < 64`) with 2-tick weighted budget `q`.
Returns `(some true, q')` if `u2 % k == 0` (continue VN), `(some false, q')` if `u2 % k ≠ 0`
(break VN), or `(none, q')` on budget abort (`q < 2`). -/
def klein1DBernK (k : Nat) (q : Nat) : ProbComp (Option Bool × Nat) :=
  if hq : q < 2 then pure (none, q)
  else do
    let u2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    if kleinBernKLim k ≤ u2.toNat then
      klein1DBernK k (q - 2)
    else if u2.toNat % k = 0 then
      pure (some true, q - 2)
    else
      pure (some false, q - 2)
termination_by q

theorem klein1DBernE_q_le : ∀ (e q : Nat) (r : Option Bool × Nat),
    r ∈ support (klein1DBernE e q) → r.2 ≤ q := by
  intro e
  induction e with
  | zero =>
    intro q r hr
    simp only [klein1DBernE, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact le_rfl
  | succ e ih =>
    intro q r hr
    unfold klein1DBernE at hr
    by_cases hq : q < 1
    · simp only [hq, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact le_rfl
    · simp only [hq, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨uLo, _, uHi, _, hr⟩
      split_ifs at hr
      · exact (ih (q - 1) r hr).trans (by omega)
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr; omega

theorem klein1DBernK_q_le (k : Nat) : ∀ (q : Nat) (r : Option Bool × Nat),
    r ∈ support (klein1DBernK k q) → r.2 ≤ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro r hr
    unfold klein1DBernK at hr
    by_cases hq : q < 2
    · simp only [hq, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact le_rfl
    · simp only [hq, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨u2, _, hr⟩
      split_ifs at hr
      · exact (ih (q - 2) (by omega) r hr).trans (by omega)
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr; omega
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr; omega

/-- Pure `ProbComp` model of Von Neumann `Bern(exp(-p_frac / 2^64))` starting at index `k ≥ 1`
with weighted-tick budget `q`. Truncates deterministically at `k ≥ 64` (reject). -/
def klein1DVN (p_frac : Nat) (k : Nat) (q : Nat) : ProbComp (Option Bool × Nat) :=
  if _hq : q < 1 then pure (none, q)
  else do
    let u1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    if p_frac ≤ u1.toNat then
      pure (some (decide (k % 2 = 1)), q - 1)
    else if k = 1 then
      klein1DVN p_frac 2 (q - 1)
    else if k = 2 then do
      let u2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      if u2.toNat % 2 = 1 then pure (some false, q - 1)
      else klein1DVN p_frac 3 (q - 1)
    else if 64 ≤ k then
      pure (some false, q - 1)
    else do
      let res ← klein1DBernK k (q - 1)
      match res.1 with
      | none => pure (none, res.2)
      | some false => pure (some (decide (k % 2 = 1)), res.2)
      | some true => klein1DVN p_frac (k + 1) (min res.2 (q - 1))
termination_by q

theorem klein1DVN_q_le (p_frac : Nat) : ∀ (q k : Nat) (r : Option Bool × Nat),
    r ∈ support (klein1DVN p_frac k q) → r.2 ≤ q := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro k r hr
    unfold klein1DVN at hr
    by_cases hq : q < 1
    · simp only [hq, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact le_rfl
    · simp only [hq, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨u1, _, hr⟩
      by_cases hu1 : p_frac ≤ u1.toNat
      · simp only [hu1, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
        subst hr; omega
      · simp only [hu1, ↓reduceIte] at hr
        by_cases hk1 : k = 1
        · simp only [hk1, ↓reduceIte] at hr
          exact (ih (q - 1) (by omega) 2 r hr).trans (by omega)
        · simp only [hk1, ↓reduceIte] at hr
          by_cases hk2 : k = 2
          · simp only [hk2, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
            rcases hr with ⟨u2, _, hr⟩
            split_ifs at hr
            · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
            · exact (ih (q - 1) (by omega) 3 r hr).trans (by omega)
          · simp only [hk2, ↓reduceIte] at hr
            by_cases hk64 : 64 ≤ k
            · simp only [hk64, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
              subst hr; omega
            · simp only [hk64, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
              rcases hr with ⟨res, hres, hr⟩
              have hres_le := klein1DBernK_q_le k (q - 1) res hres
              cases h1 : res.1 with
              | none =>
                rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
                subst hr; omega
              | some b =>
                rw [h1] at hr
                cases b with
                | false =>
                  simp only [support_pure, Set.mem_singleton_iff] at hr
                  subst hr; omega
                | true =>
                  exact (ih (min res.2 (q - 1)) (by omega) (k + 1) r hr).trans (by omega)

/-- Exact pure `ProbComp` model of 1D shifted discrete Gaussian sampler (`klein1DCode`).
Returns `(some z_j, q')` on accept (`z_j ∈ [-2^56, 2^56)`, `q' + 6 ≤ q`), or `(none, q')` on
budget/range abort (`q' ≤ q`). -/
def klein1DModel (p : KleinCoordParam) (c_fp : Nat) (z_base : Int) (q : Nat) :
    ProbComp (Option Int × Nat) :=
  if hq : q < 5 then pure (none, q)
  else do
    let w0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
    if w0.toNat % 2 ^ 24 = 0 then
      klein1DModel p c_fp z_base (q - 5)
    else do
      let w2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let prop := kleinProposalEval p c_fp z_base w0 w2
      if 96 ≤ prop.eInt then
        klein1DModel p c_fp z_base (q - 5)
      else do
        let re ← klein1DBernE prop.eInt (q - 5)
        match re.1 with
        | none => pure (none, re.2)
        | some false => klein1DModel p c_fp z_base (min re.2 (q - 5))
        | some true => do
          let rvn ← klein1DVN prop.pFrac 1 (min re.2 (q - 5))
          match rvn.1 with
          | none => pure (none, rvn.2)
          | some false => klein1DModel p c_fp z_base (min rvn.2 (q - 5))
          | some true =>
            if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then
              pure (some prop.zCand, rvn.2)
            else
              pure (none, rvn.2)
termination_by q

theorem klein1DModel_support (p : KleinCoordParam) (c_fp : Nat) (z_base : Int) :
    ∀ (q : Nat) (r : Option Int × Nat),
      r ∈ support (klein1DModel p c_fp z_base q) →
        r.2 ≤ q ∧
        (∀ z, r.1 = some z → -(2 ^ 56 : Int) ≤ z ∧ z < 2 ^ 56 ∧ r.2 + 6 ≤ q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro r hr
    unfold klein1DModel at hr
    by_cases hq : q < 5
    · simp only [hq, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact ⟨le_rfl, fun _ h => by cases h⟩
    · simp only [hq, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
      rcases hr with ⟨w0, _, hr⟩
      by_cases hw0 : w0.toNat % 2 ^ 24 = 0
      · simp only [hw0, ↓reduceIte] at hr
        obtain ⟨hle, hok⟩ := ih (q - 5) (by omega) r hr
        exact ⟨by omega, fun z hz => let ⟨a, b, c⟩ := hok z hz; ⟨a, b, by omega⟩⟩
      · simp only [hw0, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
        rcases hr with ⟨w2, _, hr⟩
        set prop := kleinProposalEval p c_fp z_base w0 w2
        by_cases he : 96 ≤ prop.eInt
        · simp only [he, ↓reduceIte] at hr
          obtain ⟨hle, hok⟩ := ih (q - 5) (by omega) r hr
          exact ⟨by omega, fun z hz => let ⟨a, b, c⟩ := hok z hz; ⟨a, b, by omega⟩⟩
        · simp only [he, ↓reduceIte, support_bind, Set.mem_iUnion] at hr
          rcases hr with ⟨re, hre, hr⟩
          have hre_le := klein1DBernE_q_le prop.eInt (q - 5) re hre
          cases hre1 : re.1 with
          | none =>
            rw [hre1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
            subst hr; exact ⟨by omega, fun _ h => by cases h⟩
          | some be =>
            rw [hre1] at hr
            cases be with
            | false =>
              obtain ⟨hle, hok⟩ := ih (min re.2 (q - 5)) (by omega) r hr
              exact ⟨by omega, fun z hz => let ⟨a, b, c⟩ := hok z hz; ⟨a, b, by omega⟩⟩
            | true =>
              simp only [support_bind, Set.mem_iUnion] at hr
              rcases hr with ⟨rvn, hrvn, hr⟩
              have hrvn_le := klein1DVN_q_le prop.pFrac (min re.2 (q - 5)) 1 rvn hrvn
              have hrvn_lt_of_some : ∀ b, rvn.1 = some b → rvn.2 + 1 ≤ min re.2 (q - 5) := by
                intro b hb
                unfold klein1DVN at hrvn
                by_cases hq1 : min re.2 (q - 5) < 1
                · simp only [hq1, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hrvn
                  subst hrvn; cases hb
                · simp only [hq1, ↓reduceDIte, support_bind, Set.mem_iUnion] at hrvn
                  rcases hrvn with ⟨u1, _, hrvn⟩
                  split_ifs at hrvn
                  · simp only [support_pure, Set.mem_singleton_iff] at hrvn; subst hrvn; omega
                  · have := klein1DVN_q_le prop.pFrac (min re.2 (q - 5) - 1) 2 rvn hrvn; omega
              cases hrvn1 : rvn.1 with
              | none =>
                rw [hrvn1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
                subst hr; exact ⟨by omega, fun _ h => by cases h⟩
              | some bvn =>
                rw [hrvn1] at hr
                cases bvn with
                | false =>
                  obtain ⟨hle, hok⟩ := ih (min rvn.2 (q - 5)) (by omega) r hr
                  exact ⟨by omega, fun z hz => let ⟨a, b, c⟩ := hok z hz; ⟨a, b, by omega⟩⟩
                | true =>
                  have hlt1 := hrvn_lt_of_some true hrvn1
                  split_ifs at hr with hrg
                  · simp only [support_pure, Set.mem_singleton_iff] at hr
                    subst hr
                    refine ⟨by omega, fun z hz => ?_⟩
                    cases hz
                    exact ⟨hrg.1, hrg.2, by omega⟩
                  · simp only [support_pure, Set.mem_singleton_iff] at hr
                    subst hr; exact ⟨by omega, fun _ h => by cases h⟩

/-- Pure `ProbComp` coordinate loop for `rem` remaining coordinates (`j = rem - 1` down to `0`),
accumulating suffix vector `zSuff : List Int` (of length `m - rem`, holding `[z_rem, ..., z_{m-1}]`). -/
def kleinNDCoordLoop (m : Nat) (M : Nat → Nat → Int) (params : Nat → KleinCoordParam) :
    Nat → List Int → Nat → ProbComp (Option (List Int) × Nat)
  | 0, zSuff, q => pure (some zSuff, q)
  | rem + 1, zSuff, q =>
    let j := rem
    let acc : Int :=
      ∑ t ∈ Finset.range (m - 1 - j), M (j + 1 + t) j * zSuff.getD t 0
    let z_base : Int := acc / (2 ^ 126 : Int)
    let c_fp : Nat := (acc % (2 ^ 126 : Int)).toNat / 2 ^ 80
    do
      let res ← klein1DModel (params j) c_fp z_base q
      match res.1 with
      | none => pure (none, res.2)
      | some zj => kleinNDCoordLoop m M params rem (zj :: zSuff) res.2

/-- Exact pure `ProbComp` model of `kleinNDCode`: samples `z ∈ ℤ^m` via `kleinNDCoordLoop`
and shifts every coordinate left by `shift ∈ [0, 3]` (multiplying by `2^shift`). -/
def kleinNDModel (m : Nat) (M : Nat → Nat → Int) (params : Nat → KleinCoordParam)
    (shift q : Nat) : ProbComp (Option (List Int) × Nat) := do
  let res ← kleinNDCoordLoop m M params m [] q
  match res.1 with
  | none => pure (none, res.2)
  | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : Int))), res.2)

theorem kleinNDCoordLoop_support (m : Nat) (M : Nat → Nat → Int) (params : Nat → KleinCoordParam) :
    ∀ (rem : Nat) (zSuff : List Int) (q : Nat) (r : Option (List Int) × Nat),
      r ∈ support (kleinNDCoordLoop m M params rem zSuff q) →
        r.2 ≤ q ∧
        (∀ zs, r.1 = some zs →
          zs.length = rem + zSuff.length ∧
          r.2 + 6 * rem ≤ q ∧
          (∀ i, i < rem → -(2 ^ 56 : Int) ≤ zs.getD i 0 ∧ zs.getD i 0 < 2 ^ 56)) := by
  intro rem
  induction rem with
  | zero =>
    intro zSuff q r hr
    simp only [kleinNDCoordLoop, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨le_rfl, fun zs hzs => by
      cases hzs
      exact ⟨by omega, by omega, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ rem ih =>
    intro zSuff q r hr
    simp only [kleinNDCoordLoop, support_bind, Set.mem_iUnion] at hr
    rcases hr with ⟨res, hres, hr⟩
    obtain ⟨hq1, hok1⟩ := klein1DModel_support _ _ _ q res hres
    cases h1 : res.1 with
    | none =>
      rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact ⟨hq1, fun _ h => by cases h⟩
    | some zj =>
      rw [h1] at hr
      obtain ⟨hlo_z, hhi_z, hq_sub⟩ := hok1 zj h1
      obtain ⟨hq2, hok2⟩ := ih (zj :: zSuff) res.2 r hr
      refine ⟨hq2.trans hq1, fun zs hzs => ?_⟩
      obtain ⟨hlen, hq_rem, hbd⟩ := hok2 zs hzs
      refine ⟨by simp only [List.length_cons] at hlen; omega, by omega, fun i hi => ?_⟩
      by_cases hilt : i < rem
      · exact hbd i hilt
      · have hieq : i = rem := by omega
        -- Prove zs[rem] = zj by tracking suffix preservation!
        have hsuff : ∀ (k : Nat) (l : List Int) (qk : Nat) (rk : Option (List Int) × Nat),
            rk ∈ support (kleinNDCoordLoop m M params k l qk) →
            ∀ zs', rk.1 = some zs' → zs'.drop k = l := by
          intro k
          induction k with
          | zero =>
            intro l qk rk hrk zs' hzs'
            simp only [kleinNDCoordLoop, support_pure, Set.mem_singleton_iff] at hrk
            subst hrk; cases hzs'; rfl
          | succ k ihk =>
            intro l qk rk hrk zs' hzs'
            simp only [kleinNDCoordLoop, support_bind, Set.mem_iUnion] at hrk
            rcases hrk with ⟨r1, _, hrk⟩
            cases hr1 : r1.1 with
            | none =>
              rw [hr1] at hrk; simp only [support_pure, Set.mem_singleton_iff] at hrk
              subst hrk; cases hzs'
            | some z0 =>
              rw [hr1] at hrk
              have hd := ihk (z0 :: l) r1.2 rk hrk zs' hzs'
              have hdrop : zs'.drop (k + 1) = (zs'.drop k).tail := by
                rw [← List.drop_drop, List.drop_one]
              rw [hdrop, hd]; rfl
        have hd := hsuff rem (zj :: zSuff) res.2 r hr zs hzs
        have hget : zs.getD rem 0 = zj := by
          have hlt_len : rem < zs.length := by simp only [List.length_cons] at hlen; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len]
          have h0 : (zs.drop rem)[0]? = some zj := by rw [hd]; rfl
          rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt_len] at h0
          cases h0; rfl
        rw [hieq, hget]
        exact ⟨hlo_z, hhi_z⟩

-- =====================================================================
-- Section 3: Pure BitVec Arithmetic Lemmas (`qcntSub`, `mul128>>132`, `range56`, `extract`)
-- =====================================================================

/-- Exact 64-bit borrow relation for unsigned subtraction `a - b`. -/
theorem bv64_sub_borrow_eq (a b : BitVec 64) :
    (a - b).toNat + b.toNat = a.toNat + (if BitVec.ult a b then 1#64 else 0#64).toNat * 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : BitVec.ult a b = true
  · simp only [h, ↓reduceIte]
    have hlt : a.toNat < b.toNat := BitVec.ult_iff_toNat_lt.mp h
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  · have hf : BitVec.ult a b = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun hlt => h (BitVec.ult_iff_toNat_lt.mpr hlt)
    rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl]; omega

/-- Pure 256-bit borrow chain arithmetic for `qcntSubCode delta` (`delta < 2048`). -/
theorem qcnt256_sub_arith (w0 w1 w2 w3 : BitVec 64) {d : Nat} (hd : d < 2048) :
    let dv := BitVec.ofNat 64 d
    let b0 := if BitVec.ult w0 dv then 1#64 else 0#64
    let w0' := w0 - dv
    let b1 := if BitVec.ult w1 b0 then 1#64 else 0#64
    let w1' := w1 - b0
    let b2 := if BitVec.ult w2 b1 then 1#64 else 0#64
    let w2' := w2 - b1
    let b3 := if BitVec.ult w3 b2 then 1#64 else 0#64
    let w3' := w3 - b2
    (b3 = 0#64 ↔ d ≤ qcnt256Val w0 w1 w2 w3) ∧
    (b3 = 0#64 → qcnt256Val w0' w1' w2' w3' = qcnt256Val w0 w1 w2 w3 - d) := by
  dsimp only
  set dv := BitVec.ofNat 64 d
  set b0 := if BitVec.ult w0 dv then 1#64 else 0#64
  set b1 := if BitVec.ult w1 b0 then 1#64 else 0#64
  set b2 := if BitVec.ult w2 b1 then 1#64 else 0#64
  set b3 := if BitVec.ult w3 b2 then 1#64 else 0#64
  have h0 := bv64_sub_borrow_eq w0 dv
  have h1 := bv64_sub_borrow_eq w1 b0
  have h2 := bv64_sub_borrow_eq w2 b1
  have h3 := bv64_sub_borrow_eq w3 b2
  have hdv : dv.toNat = d := bv64_toNat_eq (by omega)
  rw [hdv] at h0
  have hcomb : qcnt256Val (w0 - dv) (w1 - b0) (w2 - b1) (w3 - b2) + d =
      qcnt256Val w0 w1 w2 w3 + b3.toNat * 2 ^ 256 := by
    unfold qcnt256Val
    have p128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    have p192 : (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 := by norm_num
    have p256 : (2 : Nat) ^ 256 = 2 ^ 192 * 2 ^ 64 := by norm_num
    nlinarith
  have hlt1 : qcnt256Val w0 w1 w2 w3 < 2 ^ 256 := by
    unfold qcnt256Val
    have := w0.isLt; have := w1.isLt; have := w2.isLt; have := w3.isLt
    omega
  have hlt2 : qcnt256Val (w0 - dv) (w1 - b0) (w2 - b1) (w3 - b2) < 2 ^ 256 := by
    unfold qcnt256Val
    have := (w0 - dv).isLt; have := (w1 - b0).isLt; have := (w2 - b1).isLt; have := (w3 - b2).isLt
    omega
  have hb3_cases : b3 = 0#64 ∨ b3 = 1#64 := by
    dsimp only [b3]; split_ifs <;> simp only [or_true, true_or]
  constructor
  · constructor
    · intro hb0
      rw [hb0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hcomb
      omega
    · intro hle
      rcases hb3_cases with h | h
      · exact h
      · rw [h, show (1#64).toNat = 1 from rfl, Nat.one_mul] at hcomb
        omega
  · intro hb0
    rw [hb0, show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero] at hcomb
    omega

/-- Helper: unsigned carry for `a + b`. -/
theorem bv64_add_carry_nat (a b : BitVec 64) :
    (a + b).toNat + (if BitVec.ult (a + b) b then 1#64 else 0#64).toNat * 2 ^ 64 =
      a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : BitVec.ult (a + b) b = true
  · simp only [h, ↓reduceIte]
    have hlt : (a + b).toNat < b.toNat := BitVec.ult_iff_toNat_lt.mp h
    rw [BitVec.toNat_add] at hlt ⊢
    rw [show (1#64).toNat = 1 from rfl]; omega
  · have hf : BitVec.ult (a + b) b = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hge : b.toNat ≤ (a + b).toNat :=
      Nat.le_of_not_lt fun hlt => h (BitVec.ult_iff_toNat_lt.mpr hlt)
    rw [BitVec.toNat_add] at hge ⊢
    rw [show (0#64).toNat = 0 from rfl]; omega

/-- Pure BitVec shift-combine lemma for `1 ≤ r < 64` (public copy for `Klein`). -/
theorem bv64_shift_or_nat (a1 a2 : BitVec 64) {r : Nat} (hr0 : 0 < r) (hr64 : r < 64) :
    ((a1 >>> r) ||| (a2 <<< (64 - r))).toNat =
      ((a1.toNat + a2.toNat * 2 ^ 64) / 2 ^ r) % 2 ^ 64 := by
  have ha1 := a1.isLt; have ha2 := a2.isLt
  have h1 : (a1 >>> r).toNat = a1.toNat / 2 ^ r := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : (a2 <<< (64 - r)).toNat = (a2.toNat * 2 ^ (64 - r)) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by
    rw [← Nat.pow_add, show r + (64 - r) = 64 by omega]
  have hlt1 : a1.toNat / 2 ^ r < 2 ^ (64 - r) :=
    Nat.div_lt_of_lt_mul (hpow ▸ ha1)
  have hmod2 : (a2.toNat * 2 ^ (64 - r)) % 2 ^ 64 = (a2.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    rw [hpow, Nat.mul_mod_mul_right]
  have hrem_lt : a2.toNat % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  have hsum_lt : a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r) < 2 ^ 64 := by
    rw [hpow]
    have hmul : (a2.toNat % 2 ^ r) * 2 ^ (64 - r) ≤ (2 ^ r - 1) * 2 ^ (64 - r) :=
      Nat.mul_le_mul_right _ (by omega)
    have hadd : (2 ^ r - 1) * 2 ^ (64 - r) + 2 ^ (64 - r) = 2 ^ r * 2 ^ (64 - r) := by
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      zify [hpos]; ring
    omega
  have hdisj : ((a1 >>> r) ||| (a2 <<< (64 - r))).toNat =
      a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_or, Nat.testBit_or, h1, h2, hmod2]
    have hmul_tb : ((a2.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i =
        (decide (64 - r ≤ i) && (a2.toNat % 2 ^ r).testBit (i - (64 - r))) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    have hsum_tb : (a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r)).testBit i =
        if i < 64 - r then (a1.toNat / 2 ^ r).testBit i
        else (a2.toNat % 2 ^ r).testBit (i - (64 - r)) := by
      by_cases hi : i < 64 - r
      · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show i + 1 ≤ 64 - r by omega)
        have hdiv_eq : (a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r)) / 2 ^ i =
            (a1.toNat / 2 ^ r) / 2 ^ i + (a2.toNat % 2 ^ r) * (2 * c) := by
          rw [hc, show (a2.toNat % 2 ^ r) * (2 ^ (i + 1) * c) =
              ((a2.toNat % 2 ^ r) * (2 * c)) * 2 ^ i by rw [Nat.pow_succ]; ring,
              Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv_eq, show (a2.toNat % 2 ^ r) * (2 * c) = 2 * ((a2.toNat % 2 ^ r) * c) by ring,
            Nat.add_mul_mod_self_left]
      · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
        have hpow_i : 2 ^ i = 2 ^ (64 - r) * 2 ^ (i - (64 - r)) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow_i, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt hlt1, Nat.zero_add]
    rw [hmul_tb, hsum_tb]
    by_cases hi : i < 64 - r
    · simp only [hi, show ¬(64 - r ≤ i) by omega, decide_false, Bool.false_and, Bool.or_false, ↓reduceIte]
    · have h0 : (a1.toNat / 2 ^ r).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hi, show 64 - r ≤ i by omega, decide_true, Bool.true_and, h0, Bool.false_or, ↓reduceIte]
  rw [hdisj]
  have hdiv : (a1.toNat + a2.toNat * 2 ^ 64) / 2 ^ r =
      a1.toNat / 2 ^ r + a2.toNat * 2 ^ (64 - r) := by
    rw [hpow, show a2.toNat * (2 ^ r * 2 ^ (64 - r)) = (a2.toNat * 2 ^ (64 - r)) * 2 ^ r by ring,
        Nat.add_mul_div_right _ _ (by positivity)]
  rw [hdiv]
  have hdecomp : a2.toNat = a2.toNat % 2 ^ r + (a2.toNat / 2 ^ r) * 2 ^ r := by
    have hdm := Nat.div_add_mod a2.toNat (2 ^ r); rw [Nat.mul_comm] at hdm; omega
  have hsplit : a1.toNat / 2 ^ r + a2.toNat * 2 ^ (64 - r) =
      (a1.toNat / 2 ^ r + (a2.toNat % 2 ^ r) * 2 ^ (64 - r)) + (a2.toNat / 2 ^ r) * 2 ^ 64 := by
    conv_lhs => rw [hdecomp]
    rw [hpow]; ring
  rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_lt]

/-- Exact 7-multiplication `128×128 >> 132` arithmetic theorem for `d_fp^2 * inv_sig2_fp >> 132`. -/
theorem mul128_shr132_arith (dFp iLo iHi : BitVec 64) :
    let d2Lo := dFp * dFp
    let d2Hi := rv64_mulhu dFp dFp
    let hi00 := rv64_mulhu d2Lo iLo
    let lo01 := d2Lo * iHi
    let hi01 := rv64_mulhu d2Lo iHi
    let lo10 := d2Hi * iLo
    let hi10 := rv64_mulhu d2Hi iLo
    let lo11 := d2Hi * iHi
    let hi11 := rv64_mulhu d2Hi iHi
    let s1a := hi00 + lo01
    let c1a := if BitVec.ult s1a lo01 then 1#64 else 0#64
    let p1 := s1a + lo10
    let c1b := if BitVec.ult p1 lo10 then 1#64 else 0#64
    let c12 := c1a + c1b
    let t2a := c12 + hi01
    let c2a := if BitVec.ult t2a hi01 then 1#64 else 0#64
    let t2b := t2a + hi10
    let c2b := if BitVec.ult t2b hi10 then 1#64 else 0#64
    let c23a := c2a + c2b
    let p2 := t2b + lo11
    let c2c := if BitVec.ult p2 lo11 then 1#64 else 0#64
    let c23 := c23a + c2c
    let p3 := hi11 + c23
    let term1Lo := (p2 >>> 4) ||| (p3 <<< 60)
    let term1Hi := p3 >>> 4
    term1Lo.toNat + term1Hi.toNat * 2 ^ 64 =
      (dFp.toNat * dFp.toNat * (iLo.toNat + iHi.toNat * 2 ^ 64)) / 2 ^ 132 ∧
    term1Hi.toNat < 2 ^ 60 := by
  dsimp only
  set d2Lo := dFp * dFp; set d2Hi := rv64_mulhu dFp dFp
  set lo00 := d2Lo * iLo; set hi00 := rv64_mulhu d2Lo iLo
  set lo01 := d2Lo * iHi; set hi01 := rv64_mulhu d2Lo iHi
  set lo10 := d2Hi * iLo; set hi10 := rv64_mulhu d2Hi iLo
  set lo11 := d2Hi * iHi; set hi11 := rv64_mulhu d2Hi iHi
  set s1a := hi00 + lo01
  set c1a := if BitVec.ult s1a lo01 then 1#64 else 0#64
  set p1 := s1a + lo10
  set c1b := if BitVec.ult p1 lo10 then 1#64 else 0#64
  set c12 := c1a + c1b
  set t2a := c12 + hi01
  set c2a := if BitVec.ult t2a hi01 then 1#64 else 0#64
  set t2b := t2a + hi10
  set c2b := if BitVec.ult t2b hi10 then 1#64 else 0#64
  set c23a := c2a + c2b
  set p2 := t2b + lo11
  set c2c := if BitVec.ult p2 lo11 then 1#64 else 0#64
  set c23 := c23a + c2c
  set p3 := hi11 + c23
  have hd2 := rv64_mul_mulhu_combine dFp dFp
  have hm00 := rv64_mul_mulhu_combine d2Lo iLo
  have hm01 := rv64_mul_mulhu_combine d2Lo iHi
  have hm10 := rv64_mul_mulhu_combine d2Hi iLo
  have hm11 := rv64_mul_mulhu_combine d2Hi iHi
  have hc1a_le : c1a.toNat ≤ 1 := by dsimp only [c1a]; split_ifs <;> decide
  have hc1b_le : c1b.toNat ≤ 1 := by dsimp only [c1b]; split_ifs <;> decide
  have hc2a_le : c2a.toNat ≤ 1 := by dsimp only [c2a]; split_ifs <;> decide
  have hc2b_le : c2b.toNat ≤ 1 := by dsimp only [c2b]; split_ifs <;> decide
  have hc2c_le : c2c.toNat ≤ 1 := by dsimp only [c2c]; split_ifs <;> decide
  have hc12_nat : c12.toNat = c1a.toNat + c1b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hc23a_nat : c23a.toNat = c2a.toNat + c2b.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hc23_nat : c23.toNat = c2a.toNat + c2b.toNat + c2c.toNat := by
    rw [BitVec.toNat_add, hc23a_nat, Nat.mod_eq_of_lt (by omega)]
  have ha1a := bv64_add_carry_nat hi00 lo01
  have ha1b := bv64_add_carry_nat s1a lo10
  have ha2a := bv64_add_carry_nat c12 hi01
  have ha2b := bv64_add_carry_nat t2a hi10
  have ha2c := bv64_add_carry_nat t2b lo11
  have hprod_eq :
      dFp.toNat * dFp.toNat * (iLo.toNat + iHi.toNat * 2 ^ 64) =
      lo00.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 +
        (hi11.toNat + c23.toNat) * 2 ^ 192 := by
    have h1 : dFp.toNat * dFp.toNat = d2Lo.toNat + d2Hi.toNat * 2 ^ 64 := hd2.symm
    rw [h1]
    have hexp : (d2Lo.toNat + d2Hi.toNat * 2 ^ 64) * (iLo.toNat + iHi.toNat * 2 ^ 64) =
        d2Lo.toNat * iLo.toNat +
        (d2Lo.toNat * iHi.toNat + d2Hi.toNat * iLo.toNat) * 2 ^ 64 +
        (d2Hi.toNat * iHi.toNat) * 2 ^ 128 := by ring
    rw [hexp, ← hm00, ← hm01, ← hm10, ← hm11]
    have hL1 : p1.toNat + c12.toNat * 2 ^ 64 = hi00.toNat + lo01.toNat + lo10.toNat := by
      rw [hc12_nat]; nlinarith
    have hL2 : p2.toNat + c23.toNat * 2 ^ 64 =
        c12.toNat + hi01.toNat + hi10.toNat + lo11.toNat := by
      rw [hc23_nat]; nlinarith
    have p128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
    have p192 : (2 : Nat) ^ 192 = 2 ^ 128 * 2 ^ 64 := by norm_num
    nlinarith
  have hp3_no_ovf : hi11.toNat + c23.toNat < 2 ^ 64 := by
    have hlt_d2 : dFp.toNat * dFp.toNat < 2 ^ 128 := by
      have := dFp.isLt; nlinarith
    have hlt_i : iLo.toNat + iHi.toNat * 2 ^ 64 < 2 ^ 128 := by
      have := iLo.isLt; have := iHi.isLt; omega
    have hlt_all : dFp.toNat * dFp.toNat * (iLo.toNat + iHi.toNat * 2 ^ 64) < 2 ^ 256 := by
      have hmul := Nat.mul_lt_mul'' hlt_d2 hlt_i
      have : (2 : Nat) ^ 128 * 2 ^ 128 = 2 ^ 256 := by norm_num
      omega
    rw [hprod_eq] at hlt_all
    have : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by norm_num
    nlinarith
  have hp3_nat : p3.toNat = hi11.toNat + c23.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hp3_no_ovf]
  have hdiv128 : (dFp.toNat * dFp.toNat * (iLo.toNat + iHi.toNat * 2 ^ 64)) / 2 ^ 128 =
      p2.toNat + p3.toNat * 2 ^ 64 := by
    rw [hprod_eq, ← hp3_nat]
    have hlow : lo00.toNat + p1.toNat * 2 ^ 64 < 2 ^ 128 := by
      have := lo00.isLt; have := p1.isLt; omega
    have hrw : lo00.toNat + p1.toNat * 2 ^ 64 + p2.toNat * 2 ^ 128 + p3.toNat * 2 ^ 192 =
        (lo00.toNat + p1.toNat * 2 ^ 64) + (p2.toNat + p3.toNat * 2 ^ 64) * 2 ^ 128 := by ring
    rw [hrw, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hdiv132 : (dFp.toNat * dFp.toNat * (iLo.toNat + iHi.toNat * 2 ^ 64)) / 2 ^ 132 =
      (p2.toNat + p3.toNat * 2 ^ 64) / 2 ^ 4 := by
    rw [show (2 : Nat) ^ 132 = 2 ^ 128 * 2 ^ 4 by norm_num, ← Nat.div_div_eq_div_mul, hdiv128]
  have hlo : ((p2 >>> 4) ||| (p3 <<< 60)).toNat = ((p2.toNat + p3.toNat * 2 ^ 64) / 2 ^ 4) % 2 ^ 64 :=
    bv64_shift_or_nat p2 p3 (by decide) (by decide)
  have hhi : (p3 >>> 4).toNat = ((p2.toNat + p3.toNat * 2 ^ 64) / 2 ^ 4) / 2 ^ 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        show 2 ^ 4 * 2 ^ 64 = 2 ^ 64 * 2 ^ 4 by ring, ← Nat.div_div_eq_div_mul]
    have hp2 := p2.isLt
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hp2, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · rw [hdiv132, hlo, hhi]
    have hdm := Nat.div_add_mod ((p2.toNat + p3.toNat * 2 ^ 64) / 2 ^ 4) (2 ^ 64)
    omega
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hp3 := p3.isLt; omega

/-- Exact 4-instruction range guard `z ∈ [-2^56, 2^56)` via `(z >>a 56) + 1 <u 2`. -/
theorem bv64_range56_iff (z : BitVec 64) :
    BitVec.ult (BitVec.sshiftRight z 56 + 1#64) 2#64 = true ↔
      -(2 ^ 56 : Int) ≤ z.toInt ∧ z.toInt < (2 ^ 56 : Int) := by
  rw [BitVec.ult_iff_toNat_lt, show (2#64).toNat = 2 from rfl]
  set q := BitVec.sshiftRight z 56
  have hq : q.toInt = z.toInt / (2 ^ 56 : Int) := bv64_sshiftRight_toInt z 56
  have hz_lo : -(2 ^ 63 : Int) ≤ z.toInt := by simpa using z.le_toInt
  have hz_hi : z.toInt < (2 ^ 63 : Int) := by simpa using z.toInt_lt
  have hq_lo : -(2 ^ 7 : Int) ≤ q.toInt := by omega
  have hq_hi : q.toInt < (2 ^ 7 : Int) := by omega
  have hq_nat : q.toNat = if 0 ≤ q.toInt then q.toInt.toNat else (q.toInt + 2 ^ 64).toNat := by
    rw [bv64_toInt_eq q] at hq_lo hq_hi ⊢
    have hql := q.isLt
    by_cases h : q.toNat < 2 ^ 63
    · simp only [h, ↓reduceIte, Int.natCast_nonneg, Int.toNat_natCast]
    · simp only [h, ↓reduceIte]
      have hneg : ¬(0 ≤ (q.toNat : Int) - (2 ^ 64 : Nat)) := by push_cast; omega
      simp only [hneg, ↓reduceIte]
      have hadd : (q.toNat : Int) - ((2 ^ 64 : Nat) : Int) + (2 ^ 64 : Int) = (q.toNat : Int) := by
        push_cast; ring
      rw [hadd, Int.toNat_natCast]
  have hq1_nat : (q + 1#64).toNat = (q.toNat + 1) % 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
  rw [hq1_nat, hq_nat]
  by_cases hneg : 0 ≤ q.toInt
  · simp only [hneg, ↓reduceIte]
    have hmod : (q.toInt.toNat + 1) % 2 ^ 64 = q.toInt.toNat + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  · simp only [hneg, ↓reduceIte]
    by_cases hm1 : q.toInt = -1
    · rw [hm1]
      have hzero : (((-1 : Int) + 2 ^ 64).toNat + 1) % 2 ^ 64 = 0 := by decide
      rw [hzero]
      omega
    · have hltm1 : q.toInt ≤ -2 := by omega
      have hmod : ((q.toInt + 2 ^ 64).toNat + 1) % 2 ^ 64 = (q.toInt + 2 ^ 64).toNat + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      omega

/-- Exact extraction of `z_base = floor(A / 2^126)` and `c_fp = (A mod 2^126) / 2^80`
from signed 192-bit `A = toInt192 a0 a1 a2`. -/
theorem extract_zbase_cfp_arith (a0 a1 a2 : BitVec 64)
    (hq_lo : -(2 ^ 63 : Int) ≤ toInt192 a0 a1 a2 / (2 ^ 126 : Int))
    (hq_hi : toInt192 a0 a1 a2 / (2 ^ 126 : Int) < (2 ^ 63 : Int)) :
    ((a1 >>> 62) ||| (a2 <<< 2)).toInt = toInt192 a0 a1 a2 / (2 ^ 126 : Int) ∧
    ((a1 <<< 2) >>> 18).toNat = (toInt192 a0 a1 a2 % (2 ^ 126 : Int)).toNat / 2 ^ 80 ∧
    ((a1 <<< 2) >>> 18).toNat < 2 ^ 46 := by
  set A := toInt192 a0 a1 a2
  set U := toNat192 a0 a1 a2
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt
  have hA_eq : A = (U : Int) - (if a2.toNat < 2 ^ 63 then 0 else (2 ^ 192 : Int)) := by
    dsimp only [A, U]; rw [toInt192_eq_toNat192_sub]; split_ifs <;> omega
  have hU_eq : (U : Int) = A + (if a2.toNat < 2 ^ 63 then 0 else (2 ^ 192 : Int)) := by omega
  -- Part 1: z_base
  have hz_nat : ((a1 >>> 62) ||| (a2 <<< 2)).toNat = (U / 2 ^ 126) % 2 ^ 64 := by
    rw [show (2 : Nat) = 64 - 62 by decide, bv64_shift_or_nat a1 a2 (by decide) (by decide)]
    have hdiv64 : U / 2 ^ 64 = a1.toNat + a2.toNat * 2 ^ 64 := by
      unfold U toNat192
      have hrw : a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 =
          a0.toNat + (a1.toNat + a2.toNat * 2 ^ 64) * 2 ^ 64 := by ring
      rw [hrw, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha0, Nat.zero_add]
    rw [show (2 : Nat) ^ 126 = 2 ^ 64 * 2 ^ 62 by norm_num, ← Nat.div_div_eq_div_mul, hdiv64]
  have hz_int : ((a1 >>> 62) ||| (a2 <<< 2)).toInt = A / (2 ^ 126 : Int) := by
    set q : Int := A / (2 ^ 126 : Int)
    have hdiv_int : ((U / 2 ^ 126 : Nat) : Int) =
        q + (if a2.toNat < 2 ^ 63 then 0 else (2 ^ 66 : Int)) := by
      have hcast : ((U / 2 ^ 126 : Nat) : Int) = (U : Int) / (2 ^ 126 : Int) := by
        exact_mod_cast (Int.natCast_ediv U (2 ^ 126))
      rw [hcast, hU_eq]
      split_ifs
      · rw [Int.add_zero, Int.add_zero]
      · have hp192 : (2 ^ 192 : Int) = (2 ^ 66 : Int) * (2 ^ 126 : Int) := by norm_num
        rw [hp192, Int.add_mul_ediv_right _ _ (by positivity)]
    have hmod64 : (((a1 >>> 62) ||| (a2 <<< 2)).toNat : Int) = q % (2 ^ 64 : Int) := by
      rw [hz_nat]
      have hcast : (((U / 2 ^ 126) % 2 ^ 64 : Nat) : Int) =
          ((U / 2 ^ 126 : Nat) : Int) % (2 ^ 64 : Int) := by
        exact_mod_cast (Int.natCast_emod (U / 2 ^ 126) (2 ^ 64))
      rw [hcast, hdiv_int]
      split_ifs
      · rw [Int.add_zero]
      · have hp66 : (2 ^ 66 : Int) = (4 : Int) * (2 ^ 64 : Int) := by norm_num
        rw [hp66, Int.add_mul_emod_self_right]
    rw [bv64_toInt_eq, hmod64]
    by_cases hq : 0 ≤ q
    · have hqm : q % (2 ^ 64 : Int) = q := Int.emod_eq_of_lt hq (by omega)
      have hlt : ((a1 >>> 62) ||| (a2 <<< 2)).toNat < 2 ^ 63 := by omega
      simp only [hlt, hqm, ↓reduceIte]
    · have hqm : q % (2 ^ 64 : Int) = q + (2 ^ 64 : Int) := by
        rw [← Int.add_emod_right q _, Int.emod_eq_of_lt (by omega) (by omega)]
      have hge : ¬(((a1 >>> 62) ||| (a2 <<< 2)).toNat < 2 ^ 63) := by omega
      simp only [hge, hqm, ↓reduceIte]; push_cast; omega
  -- Part 2: c_fp
  have hmod126 : (A % (2 ^ 126 : Int)).toNat = a0.toNat + (a1.toNat % 2 ^ 62) * 2 ^ 64 := by
    have hmod_int : A % (2 ^ 126 : Int) = ((U % 2 ^ 126 : Nat) : Int) := by
      have hcast : ((U % 2 ^ 126 : Nat) : Int) = (U : Int) % (2 ^ 126 : Int) := by
        exact_mod_cast (Int.natCast_emod U (2 ^ 126))
      rw [hcast, hA_eq]
      split_ifs
      · rw [Int.sub_zero]
      · have hp : (2 ^ 192 : Int) = (2 ^ 66 : Int) * (2 ^ 126 : Int) := by norm_num
        rw [hp, Int.sub_mul_emod_self_right]
    rw [hmod_int, Int.toNat_natCast]
    unfold U toNat192
    have hdecomp : a1.toNat = a1.toNat % 2 ^ 62 + (a1.toNat / 2 ^ 62) * 2 ^ 62 := by
      have := Nat.div_add_mod a1.toNat (2 ^ 62); rw [Nat.mul_comm] at this; omega
    have hlt126 : a0.toNat + (a1.toNat % 2 ^ 62) * 2 ^ 64 < 2 ^ 126 := by
      have : a1.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by positivity)
      omega
    have hrw : a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 =
        (a0.toNat + (a1.toNat % 2 ^ 62) * 2 ^ 64) +
          (a1.toNat / 2 ^ 62 + a2.toNat * 4) * 2 ^ 126 := by
      conv_lhs => rw [hdecomp]
      ring
    rw [hrw, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt126]
  have hcfp : ((a1 <<< 2) >>> 18).toNat = (a1.toNat % 2 ^ 62) / 2 ^ 16 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have hmod : (a1.toNat * 2 ^ 2) % 2 ^ 64 = (a1.toNat % 2 ^ 62) * 4 := by
      rw [show (2 : Nat) ^ 64 = 2 ^ 62 * 2 ^ 2 by norm_num, Nat.mul_mod_mul_right]; ring
    rw [hmod, show (2 : Nat) ^ 18 = 4 * 2 ^ 16 by norm_num,
        show (a1.toNat % 2 ^ 62) * 4 = 4 * (a1.toNat % 2 ^ 62) by ring,
        Nat.mul_div_mul_left _ _ (by decide)]
  have hdiv80 : (a0.toNat + (a1.toNat % 2 ^ 62) * 2 ^ 64) / 2 ^ 80 =
      (a1.toNat % 2 ^ 62) / 2 ^ 16 := by
    rw [show (2 : Nat) ^ 80 = 2 ^ 64 * 2 ^ 16 by norm_num, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha0, Nat.zero_add]
  refine ⟨hz_int, by rw [hmod126, hdiv80, hcfp], ?_⟩
  rw [hcfp]
  have : a1.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by positivity)
  omega

-- =====================================================================
-- Section 4: Relocatable Leaf RV64IM Blocks (`li64Code`, `qcntSubCode`, `ctzStepCode`)
-- =====================================================================

/-- Build any 64-bit constant `v : BitVec 64` in 11 shift/add instructions (11 cycles, zero temp
register, zero `.rodata`, works unconditionally for ALL `2^64` values of `v`). -/
def li64Code (rd : Reg) (v : BitVec 64) : List Instruction :=
  let c5 : BitVec 12 := BitVec.ofNat 12 (v.toNat / 2 ^ 55)
  let c4 : BitVec 12 := BitVec.ofNat 12 ((v.toNat / 2 ^ 44) % 2048)
  let c3 : BitVec 12 := BitVec.ofNat 12 ((v.toNat / 2 ^ 33) % 2048)
  let c2 : BitVec 12 := BitVec.ofNat 12 ((v.toNat / 2 ^ 22) % 2048)
  let c1 : BitVec 12 := BitVec.ofNat 12 ((v.toNat / 2 ^ 11) % 2048)
  let c0 : BitVec 12 := BitVec.ofNat 12 (v.toNat % 2048)
  [ .base (.ADDI rd .x0 c5)
  , .base (.SLLI rd rd (11#6))
  , .base (.ADDI rd rd c4)
  , .base (.SLLI rd rd (11#6))
  , .base (.ADDI rd rd c3)
  , .base (.SLLI rd rd (11#6))
  , .base (.ADDI rd rd c2)
  , .base (.SLLI rd rd (11#6))
  , .base (.ADDI rd rd c1)
  , .base (.SLLI rd rd (11#6))
  , .base (.ADDI rd rd c0)
  ]

theorem li64Code_encodable (rd : Reg) (v : BitVec 64) : (li64Code rd v).all isEncodable = true :=
  rfl

/-- Exact 11-step, 11-cycle specification of `li64Code rd v` (valid for ALL `v : BitVec 64`,
clobbers ONLY `rd`, zero temp registers, zero `.rodata`!). -/
theorem li64_spec {regions : MemoryRegions} {image : Image} {base : Nat} {s : State}
    {rd : Reg} (hrd : rd ≠ .x0) (v : BitVec 64)
    (hslice : SliceAt image base (li64Code rd v))
    (hpc : s.pc = pcAt base) :
    ∃ s' : State, GuardedRuns regions image s s' 11 11 ∧
      s'.pc = pcAt (base + 11) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = v ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hv := v.isLt
  have hstep11 : ∀ a b : Nat, b < 2048 →
      (BitVec.ofNat 64 a <<< (11#6).toNat) + signExtend12 (BitVec.ofNat 12 b) =
        BitVec.ofNat 64 (a * 2048 + b) := fun a b hb => by
    rw [sext12_ofNat hb, show (11#6).toNat = 11 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.shiftLeft_eq, show 2 ^ 11 = 2048 from rfl]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  have hc5 : v.toNat / 2 ^ 55 < 2048 := by omega
  have hc4 : (v.toNat / 2 ^ 44) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hc3 : (v.toNat / 2 ^ 33) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hc2 : (v.toNat / 2 ^ 22) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hc1 : (v.toNat / 2 ^ 11) % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hc0 : v.toNat % 2048 < 2048 := Nat.mod_lt _ (by decide)
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (show 0 < 11 by decide) hpc0) hpc0 hrd
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 1) (show 1 < 11 by decide) hpc1) hpc1 hrd
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (show 2 < 11 by decide) hpc2) hpc2 hrd
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (show 3 < 11 by decide) hpc3) hpc3 hrd
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 4) (show 4 < 11 by decide) hpc4) hpc4 hrd
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 5) (show 5 < 11 by decide) hpc5) hpc5 hrd
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 6) (show 6 < 11 by decide) hpc6) hpc6 hrd
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (show 7 < 11 by decide) hpc7) hpc7 hrd
  obtain ⟨s9, r9, hpc9, hm9, hv9, hr9⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 8) (show 8 < 11 by decide) hpc8) hpc8 hrd
  obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (show 9 < 11 by decide) hpc9) hpc9 hrd
  obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 10) (show 10 < 11 by decide) hpc10) hpc10 hrd
  have h1 : s1.getReg rd = BitVec.ofNat 64 (v.toNat / 2 ^ 55) := by
    rw [hv1, sext12_ofNat hc5]
  have h3 : s3.getReg rd = BitVec.ofNat 64 (v.toNat / 2 ^ 44) := by
    rw [hv3, hv2, h1, hstep11 _ _ hc4]
    congr 1; omega
  have h5 : s5.getReg rd = BitVec.ofNat 64 (v.toNat / 2 ^ 33) := by
    rw [hv5, hv4, h3, hstep11 _ _ hc3]
    congr 1; omega
  have h7 : s7.getReg rd = BitVec.ofNat 64 (v.toNat / 2 ^ 22) := by
    rw [hv7, hv6, h5, hstep11 _ _ hc2]
    congr 1; omega
  have h9 : s9.getReg rd = BitVec.ofNat 64 (v.toNat / 2 ^ 11) := by
    rw [hv9, hv8, h7, hstep11 _ _ hc1]
    congr 1; omega
  have h11 : s11.getReg rd = v := by
    rw [hv11, hv10, h9, hstep11 _ _ hc0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hrun : GuardedRuns regions image s s11 11 11 :=
    (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
      r9).thenDo r10).thenDo r11
  refine ⟨s11, hrun, hpc11, ?_, h11, ?_⟩
  · rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · intro r hr
    exact (hr11 r hr).trans ((hr10 r hr).trans ((hr9 r hr).trans ((hr8 r hr).trans
      ((hr7 r hr).trans ((hr6 r hr).trans ((hr5 r hr).trans ((hr4 r hr).trans
        ((hr3 r hr).trans ((hr2 r hr).trans (hr1 r hr))))))))))

/-- Relocatable 13-instruction branch-free 256-bit counter subtraction (`delta < 2048`):
subtracts `delta` from `(x20, x21, x22, x23)` (`s4..s7`).
- If `delta ≤ qcnt256Val`: updates `x20..x23` and exits to `base + 13` in 13 steps / 13 cycles.
- If `qcnt256Val < delta`: leaves `x20..x23` UNCHANGED and branches to `base + abortRel` in 9 steps / 9 cycles.
Clobbers only `x5, x6, x7, x28, x29` (plus `x20..x23` on non-abort). -/
def qcntSubCode (delta abortRel : Nat) : List Instruction :=
  [ .base (.ADDI .x5  .x0  (BitVec.ofNat 12 delta))    -- 0:  x5  = delta
  , .base (.SLTU .x6  .x20 .x5)                        -- 1:  b0  = (s4 < delta)
  , .base (.SUB  .x7  .x20 .x5)                        -- 2:  w0' = s4 - delta
  , .base (.SLTU .x5  .x21 .x6)                        -- 3:  b1  = (s5 < b0)
  , .base (.SUB  .x28 .x21 .x6)                        -- 4:  w1' = s5 - b0
  , .base (.SLTU .x6  .x22 .x5)                        -- 5:  b2  = (s6 < b1)
  , .base (.SUB  .x29 .x22 .x5)                        -- 6:  w2' = s6 - b1
  , .base (.SLTU .x5  .x23 .x6)                        -- 7:  b3  = (s7 < b2)
  , .base (.BNE  .x5  .x0  (relBranchOff 8 abortRel))  -- 8:  if b3 != 0 goto abort
  , .base (.SUB  .x23 .x23 .x6)                        -- 9:  s7  = s7 - b2
  , .base (.ADDI .x20 .x7  (0 : BitVec 12))            -- 10: s4  = w0'
  , .base (.ADDI .x21 .x28 (0 : BitVec 12))            -- 11: s5  = w1'
  , .base (.ADDI .x22 .x29 (0 : BitVec 12))            -- 12: s6  = w2'
  ]

theorem qcntSubCode_length (delta abortRel : Nat) : (qcntSubCode delta abortRel).length = 13 := rfl

theorem qcntSubCode_encodable (delta abortRel : Nat) :
    (qcntSubCode delta abortRel).all isEncodable = true := by
  unfold qcntSubCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
    relBranchOff_even]
  rfl

/-- Registers preserved by `qcntSubCode` (on continue: all except `x5,x6,x7,x20..x23,x28,x29`). -/
def QcntSubPreserved (r : Reg) : Prop :=
  r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x23 ∧ r ≠ .x28 ∧ r ≠ .x29

/-- Exact relocatable specification of `qcntSubCode delta abortRel`! -/
theorem qcntSub_spec {regions : MemoryRegions} {image : Image} {base delta abortRel : Nat}
    {s : State} (hdelta : delta < 2048)
    (hlo : -(4096 : Int) ≤ 4 * ((abortRel : Int) - 8))
    (hhi : 4 * ((abortRel : Int) - 8) < 4096)
    (hslice : SliceAt image base (qcntSubCode delta abortRel))
    (hpc : s.pc = pcAt base) :
    let q := qcnt256Val (s.getReg .x20) (s.getReg .x21) (s.getReg .x22) (s.getReg .x23)
    if delta ≤ q then
      ∃ s' : State, GuardedRuns regions image s s' 13 13 ∧
        s'.pc = pcAt (base + 13) ∧ s'.mem = s.mem ∧
        qcnt256Val (s'.getReg .x20) (s'.getReg .x21) (s'.getReg .x22) (s'.getReg .x23) = q - delta ∧
        (∀ r, QcntSubPreserved r → s'.getReg r = s.getReg r)
    else
      ∃ s' : State, GuardedRuns regions image s s' 9 9 ∧
        s'.pc = pcAt (base + abortRel) ∧ s'.mem = s.mem ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s'.getReg r = s.getReg r) := by
  dsimp only
  set w0 := s.getReg .x20; set w1 := s.getReg .x21; set w2 := s.getReg .x22; set w3 := s.getReg .x23
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (show 0 < 13 by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hv2, hr2⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 1) (show 1 < 13 by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 2) (show 2 < 13 by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 3) (show 3 < 13 by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hv5, hr5⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 4) (show 4 < 13 by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hv6, hr6⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 5) (show 5 < 13 by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hv7, hr7⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 6) (show 6 < 13 by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hv8, hr8⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 7) (show 7 < 13 by decide) hpc7) hpc7 (by decide)
  have hpc8' : s8.pc = pcAt (base + 8) := by rw [hpc8]
  set dv := BitVec.ofNat 64 delta
  set b0 := if BitVec.ult w0 dv then 1#64 else 0#64
  set b1 := if BitVec.ult w1 b0 then 1#64 else 0#64
  set b2 := if BitVec.ult w2 b1 then 1#64 else 0#64
  set b3 := if BitVec.ult w3 b2 then 1#64 else 0#64
  have hs1_5 : s1.getReg .x5 = dv := by rw [hv1, sext12_ofNat hdelta]
  have hs2_6 : s2.getReg .x6 = b0 := by rw [hv2, hr1 .x20 (by decide), hs1_5]
  have hs3_7 : s3.getReg .x7 = w0 - dv := by
    rw [hv3, hr2 .x20 (by decide), hr1 .x20 (by decide), hr2 .x5 (by decide), hs1_5]
  have hs4_5 : s4.getReg .x5 = b1 := by
    rw [hv4, hr3 .x21 (by decide), hr2 .x21 (by decide), hr1 .x21 (by decide),
        hr3 .x6 (by decide), hs2_6]
  have hs5_28 : s5.getReg .x28 = w1 - b0 := by
    rw [hv5, hr4 .x21 (by decide), hr3 .x21 (by decide), hr2 .x21 (by decide), hr1 .x21 (by decide),
        hr4 .x6 (by decide), hr3 .x6 (by decide), hs2_6]
  have hs6_6 : s6.getReg .x6 = b2 := by
    rw [hv6, hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide),
        hr1 .x22 (by decide), hr5 .x5 (by decide), hs4_5]
  have hs7_29 : s7.getReg .x29 = w2 - b1 := by
    rw [hv7, hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide),
        hr2 .x22 (by decide), hr1 .x22 (by decide), hr6 .x5 (by decide), hr5 .x5 (by decide), hs4_5]
  have hs8_5 : s8.getReg .x5 = b3 := by
    rw [hv8, hr7 .x23 (by decide), hr6 .x23 (by decide), hr5 .x23 (by decide), hr4 .x23 (by decide),
        hr3 .x23 (by decide), hr2 .x23 (by decide), hr1 .x23 (by decide),
        hr7 .x6 (by decide), hs6_6]
  have hs8_oth : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → s8.getReg r = s.getReg r :=
    fun r h5 h6 h7 h28 h29 =>
      (hr8 r h5).trans ((hr7 r h29).trans ((hr6 r h6).trans ((hr5 r h28).trans
        ((hr4 r h5).trans ((hr3 r h7).trans ((hr2 r h6).trans (hr1 r h5)))))))
  have hrun8 : GuardedRuns regions image s s8 8 8 :=
    ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have hmem8 : s8.mem = s.mem := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have ⟨harith_iff, harith_eq⟩ := qcnt256_sub_arith w0 w1 w2 w3 hdelta
  by_cases hle : delta ≤ qcnt256Val w0 w1 w2 w3
  · simp only [hle, ↓reduceIte]
    have hb3_0 : b3 = 0#64 := harith_iff.mpr hle
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (show 8 < 13 by decide) hpc8') hpc8'
        (by rw [hs8_5, hb3_0, getReg_x0])
    obtain ⟨s10, r10, hpc10, hm10, hv10, hr10⟩ :=
      step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 9) (show 9 < 13 by decide) hpc9) hpc9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hv11, hr11⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (show 10 < 13 by decide) hpc10) hpc10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hv12, hr12⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (show 11 < 13 by decide) hpc11) hpc11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hv13, hr13⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (show 12 < 13 by decide) hpc12) hpc12 (by decide)
    have h13_20 : s13.getReg .x20 = w0 - dv := by
      rw [hr13 .x20 (by decide), hr12 .x20 (by decide), hv11, hr10 .x7 (by decide), hr9 .x7,
          hr8 .x7 (by decide), hr7 .x7 (by decide), hr6 .x7 (by decide), hr5 .x7 (by decide),
          hr4 .x7 (by decide), hs3_7]
    have h13_21 : s13.getReg .x21 = w1 - b0 := by
      rw [hr13 .x21 (by decide), hv12, hr11 .x28 (by decide), hr10 .x28 (by decide), hr9 .x28,
          hr8 .x28 (by decide), hr7 .x28 (by decide), hr6 .x28 (by decide), hs5_28]
    have h13_22 : s13.getReg .x22 = w2 - b1 := by
      rw [hv13, hr12 .x29 (by decide), hr11 .x29 (by decide), hr10 .x29 (by decide), hr9 .x29,
          hr8 .x29 (by decide), hs7_29]
    have h13_23 : s13.getReg .x23 = w3 - b2 := by
      rw [hr13 .x23 (by decide), hr12 .x23 (by decide), hr11 .x23 (by decide), hv10, hr9 .x23,
          hs8_oth .x23 (by decide) (by decide) (by decide) (by decide) (by decide),
          hr9 .x6, hr8 .x6 (by decide), hr7 .x6 (by decide), hs6_6]
    refine ⟨s13, ((((hrun8.thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13, hpc13,
      by rw [hm13, hm12, hm11, hm10, hm9, hmem8], ?_, ?_⟩
    · rw [h13_20, h13_21, h13_22, h13_23]; exact harith_eq hb3_0
    · intro r hp
      obtain ⟨h5, h6, h7, h20, h21, h22, h23, h28, h29⟩ := hp
      exact (hr13 r h22).trans ((hr12 r h21).trans ((hr11 r h20).trans ((hr10 r h23).trans
        ((hr9 r).trans (hs8_oth r h5 h6 h7 h28 h29)))))
  · simp only [hle, ↓reduceIte]
    have hb3_ne : b3 ≠ 0#64 := fun h => hle (harith_iff.mp h)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 8) (show 8 < 13 by decide) hpc8') hpc8'
        (by rw [hs8_5, getReg_x0]; exact hb3_ne)
        (pcAt_add_signExtend13_rel hlo hhi)
    refine ⟨s9, hrun8.thenDo r9, hpc9, by rw [hm9, hmem8], fun r h5 h6 h7 h28 h29 =>
      (hr9 r).trans (hs8_oth r h5 h6 h7 h28 h29)⟩

/-- Relocatable 4-instruction binary-search trailing-zero step for `k ∈ {16, 8, 4, 2}`:
Checks if low `k` bits of `x10` are zero (`(x10 <<< (64 - k)) == 0`); if so, adds `k` to `x11`
and shifts `x10 >>>= k`. Clobbers ONLY `x6, x10, x11`. -/
def ctzStepCode (k : Nat) : List Instruction :=
  [ .base (.SLLI .x6  .x10 (BitVec.ofNat 6 (64 - k)))
  , .base (.BNE  .x6  .x0  (relBranchOff 1 4))
  , .base (.ADDI .x11 .x11 (BitVec.ofNat 12 k))
  , .base (.SRLI .x10 .x10 (BitVec.ofNat 6 k))
  ]

theorem ctzStepCode_encodable (k : Nat) : (ctzStepCode k).all isEncodable = true := by
  unfold ctzStepCode
  simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
    relBranchOff_even]
  rfl

theorem bv64_shl_eq_zero_iff (x : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< (64 - k)) = 0#64 ↔ x.toNat % 2 ^ k = 0 := by
  have hpow : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have hnat : (x <<< (64 - k)).toNat = (x.toNat % 2 ^ k) * 2 ^ (64 - k) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hpow, Nat.mul_mod_mul_right]
  constructor
  · intro h
    have hz : (x <<< (64 - k)).toNat = 0 := by rw [h]; rfl
    rw [hnat] at hz
    have hp : 2 ^ (64 - k) ≠ 0 := by positivity
    exact (Nat.mul_eq_zero.mp hz).resolve_right hp
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [hnat, h, Nat.zero_mul]; rfl

/-- Exact relocatable specification of `ctzStepCode k` (`≤ 4` steps, `≤ 4` cycles). -/
theorem ctzStep_spec {regions : MemoryRegions} {image : Image} {base k n : Nat} {s : State}
    (hk0 : 0 < k) (hkn : k < n) (hn64 : n ≤ 64)
    (hslice : SliceAt image base (ctzStepCode k))
    (hpc : s.pc = pcAt base)
    (hg : (s.getReg .x11).toNat + k < 2 ^ 64)
    (hne : (s.getReg .x10).toNat % 2 ^ n ≠ 0) :
    ∃ s' : State, GuardedRunsLe regions image s s' 4 4 ∧
      s'.pc = pcAt (base + 4) ∧ s'.mem = s.mem ∧
      (∀ r, r ≠ .x6 → r ≠ .x10 → r ≠ .x11 → s'.getReg r = s.getReg r) ∧
      (s'.getReg .x10).toNat % 2 ^ (max k (n - k)) ≠ 0 ∧
      (s'.getReg .x11).toNat + ctzNat (max k (n - k)) (s'.getReg .x10).toNat =
        (s.getReg .x11).toNat + ctzNat n (s.getReg .x10).toNat ∧
      (s'.getReg .x11).toNat ≤ (s.getReg .x11).toNat + k := by
  have hk64 : k < 64 := by omega
  have hsh1 : (BitVec.ofNat 6 (64 - k)).toNat = 64 - k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsh2 : (BitVec.ofNat 6 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hv1, hr1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 0) (show 0 < 4 by decide) hpc0) hpc0 (by decide)
  rw [hsh1] at hv1
  have hpc1' : s1.pc = pcAt (base + 1) := by rw [hpc1]
  set x := s.getReg .x10
  set g := s.getReg .x11
  by_cases hmod : x.toNat % 2 ^ k = 0
  · have hzero : s1.getReg .x6 = 0#64 := by
      rw [hv1]; exact (bv64_shl_eq_zero_iff x hk0 hk64).mpr hmod
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 1) (show 1 < 4 by decide) hpc1') hpc1'
        (by rw [hzero, getReg_x0])
    obtain ⟨s3, r3, hpc3, hm3, hv3, hr3⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (show 2 < 4 by decide) hpc2) hpc2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hv4, hr4⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (show 3 < 4 by decide) hpc3) hpc3 (by decide)
    rw [hsh2] at hv4
    have h4_10 : s4.getReg .x10 = x >>> k := by
      rw [hv4, hr3 .x10 (by decide), hr2 .x10, hr1 .x10 (by decide)]
    have h4_11 : s4.getReg .x11 = g + BitVec.ofNat 64 k := by
      rw [hr4 .x11 (by decide), hv3, hr2 .x11, hr1 .x11 (by decide), sext12_ofNat (by omega)]
    have h4_10_nat : (s4.getReg .x10).toNat = x.toNat / 2 ^ k := by
      rw [h4_10, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h4_11_nat : (s4.getReg .x11).toNat = g.toNat + k := by
      rw [h4_11, BitVec.toNat_add, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hg]
    have hdiv_ne : (x.toNat / 2 ^ k) % 2 ^ (n - k) ≠ 0 := by
      intro hz
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨q0, hq0⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by
        rw [← Nat.pow_add, show k + (n - k) = n by omega]
      have hx : x.toNat = 2 ^ n * q := by
        have h1 : x.toNat / 2 ^ k = q0 := by rw [hq0, Nat.mul_div_right _ (by positivity)]
        rw [h1] at hq
        rw [hq0, hq, hpow]; ring
      exact hne (by rw [hx, Nat.mul_mod_right])
    have hdiv_ne_max : (s4.getReg .x10).toNat % 2 ^ (max k (n - k)) ≠ 0 := by
      rw [h4_10_nat]
      intro hz
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (Nat.le_max_right k (n - k))
      have : (x.toNat / 2 ^ k) % 2 ^ (n - k) = 0 := by
        rw [hq, hc, Nat.mul_assoc, Nat.mul_mod_right]
      exact hdiv_ne this
    have hctz : ctzNat (max k (n - k)) (x.toNat / 2 ^ k) = ctzNat (n - k) (x.toNat / 2 ^ k) :=
      ctzNat_eq_of_mod_ne_zero (Nat.le_max_right k (n - k)) hdiv_ne
    have hctz_n : ctzNat n x.toNat = k + ctzNat (n - k) (x.toNat / 2 ^ k) :=
      ctzNat_eq_of_div_pow (by omega) hmod
    refine ⟨s4, GuardedRunsLe.of_exact (((r1.thenDo r2).thenDo r3).thenDo r4), hpc4,
      by rw [hm4, hm3, hm2, hm1], ?_, hdiv_ne_max, ?_, by omega⟩
    · intro r h6 h10 h11
      exact (hr4 r h10).trans ((hr3 r h11).trans ((hr2 r).trans (hr1 r h6)))
    · rw [h4_11_nat, h4_10_nat, hctz, hctz_n]; omega
  · have hnz : s1.getReg .x6 ≠ 0#64 := fun h => hmod ((bv64_shl_eq_zero_iff x hk0 hk64).mp (hv1 ▸ h))
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 1) (show 1 < 4 by decide) hpc1') hpc1'
        (by rw [getReg_x0]; exact hnz)
        (pcAt_add_signExtend13_rel (by decide) (by decide))
    have h2_10 : s2.getReg .x10 = x := (hr2 .x10).trans (hr1 .x10 (by decide))
    have h2_11 : s2.getReg .x11 = g := (hr2 .x11).trans (hr1 .x11 (by decide))
    have hne_max : x.toNat % 2 ^ (max k (n - k)) ≠ 0 := by
      intro hz
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (Nat.le_max_left k (n - k))
      exact hmod (by rw [hq, hc, Nat.mul_assoc, Nat.mul_mod_right])
    have hctz1 : ctzNat (max k (n - k)) x.toNat = ctzNat k x.toNat :=
      ctzNat_eq_of_mod_ne_zero (Nat.le_max_left k (n - k)) hmod
    have hctz2 : ctzNat n x.toNat = ctzNat k x.toNat :=
      ctzNat_eq_of_mod_ne_zero (by omega) hmod
    refine ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by decide) (by decide), hpc2,
      by rw [hm2, hm1], fun r h6 _ _ => (hr2 r).trans (hr1 r h6), ?_, ?_, by rw [h2_11]; omega⟩
    · rw [h2_10]; exact hne_max
    · rw [h2_10, h2_11, hctz1, hctz2]

end Submission.Klein
