import Submission.W6.W14SdbkzChord

/-!
# Wave-14 Outer Schedule Convergence & In-Place `blockPotR` AEPS Combinators (`W14OuterSched`)

Pure-math Lean 4.36.0 leaf (imports ONLY `W14SdbkzChord`; compiles in parallel at `t = 0`).

Provides:
1. **Staged Outer Schedules (`OuterStage`, `gsSchedUQ24_180`)**:
   Supports arbitrary sequences of primal tours (`52 → 96 → 125 → β` pre-tours), dual tours,
   and self-dual tours, with exact all-`k ≤ n` dimension monotonicity (`gsSchedUQ24_180_mono_k`)
   and one-line `expMulCheckNat` Hermite multiplier wrapper (`gs_sched_hermite_sq_bound`).
2. **In-Place `blockPotR` AEPS Combinators (`aeps_dual_blockPot`, `aeps_left_blockPot`,
   `aeps_right_blockPot`, `aeps_left_mono_k`)**:
   Exact algebraic identities matching `shared/README-dim-33-final.md`'s `aeps_dp` tree
   combinators (`Dual`, `Left`, `Right`) directly on in-place Gram determinants `D` — zero
   basis copying, zero `EntriesFitRect` overhead, and trivial `2 ≤ k ≤ n` monotonicity!

Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 4800000

namespace HermiteSVP.W14.OuterSched

open HermiteSVP.Bkz HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W8.Poly180
open HermiteSVP.W14.SdbkzChord

/-! ## Section 1: Arbitrary Staged Primal / Dual / Self-Dual Outer Schedules -/

/-- One stage of an outer BKZ schedule: primal tours, dual tours, or self-dual (primal + dual) tours. -/
inductive OuterStage where
  | primal (β tours epsP : Nat)
  | dual   (β tours epsD : Nat)
  | sd     (β tours epsP epsD : Nat)
  deriving DecidableEq, Repr

def OuterStage.valid : OuterStage → Prop
  | .primal β _ _ => 2 ≤ β ∧ β ≤ 180
  | .dual β _ _ => 2 ≤ β ∧ β ≤ 180
  | .sd β _ _ _ => 2 ≤ β ∧ β ≤ 180

def runPrimalTours (k β epsP : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => runPrimalTours k β epsP t (gsPrimalTourEps k β epsP S)

def runDualTours (k β epsD : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => runDualTours k β epsD t (gsDualTourEps k β epsD S)

def runSDTours (k β epsP epsD : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => runSDTours k β epsP epsD t (gsDualTourEps k β epsD (gsPrimalTourEps k β epsP S))

def applyStage (k : Nat) (S : List Nat) : OuterStage → List Nat
  | .primal β tours epsP => runPrimalTours k β epsP tours S
  | .dual β tours epsD => runDualTours k β epsD tours S
  | .sd β tours epsP epsD => runSDTours k β epsP epsD tours S

/-- Evaluate any staged outer schedule starting from `gsInitList180 k`. -/
def gsSchedUQ24_180 (k : Nat) (stages : List OuterStage) : List Nat :=
  stages.foldl (applyStage k) (gsInitList180 k)

private theorem gsInitList180_mono_local {k n : Nat} (hkn : k ≤ n) :
    ∀ r ≤ k, (gsInitList180 k).getD r 0 ≤ (gsInitList180 n).getD r 0 := by
  intro r hr
  have h1 : (gsInitList180 k).getD r 0 = (r * (k - r) * LN_LLL_NAT + 1) / 2 := by
    unfold gsInitList180
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
        Option.map_some, Option.getD_some]
  have h2 : (gsInitList180 n).getD r 0 = (r * (n - r) * LN_LLL_NAT + 1) / 2 := by
    unfold gsInitList180
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
        Option.map_some, Option.getD_some]
  rw [h1, h2]
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hkn r))) 1)

private theorem runPrimalTours_mono {k n β epsP : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ (t : Nat) (Sk Sn : List Nat),
      (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (runPrimalTours k β epsP t Sk).getD r 0 ≤ (runPrimalTours n β epsP t Sn).getD r 0 := by
  intro t
  induction t with
  | zero => intro Sk Sn hle; exact hle
  | succ t' ih =>
    intro Sk Sn hle
    exact ih _ _ (gsPrimalTourEps_mono hk hkn hβ2 hβ180 hle).2.2

private theorem runDualTours_mono {k n β epsD : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∀ (t : Nat) (Sk Sn : List Nat),
      (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (runDualTours k β epsD t Sk).getD r 0 ≤ (runDualTours n β epsD t Sn).getD r 0 := by
  intro t
  induction t with
  | zero => intro Sk Sn hle; exact hle
  | succ t' ih =>
    intro Sk Sn hle
    exact ih _ _ (gsDualTourEps_mono hk hkn hle).2.2

private theorem runSDTours_mono {k n β epsP epsD : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ (t : Nat) (Sk Sn : List Nat),
      (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (runSDTours k β epsP epsD t Sk).getD r 0 ≤ (runSDTours n β epsP epsD t Sn).getD r 0 := by
  intro t
  induction t with
  | zero => intro Sk Sn hle; exact hle
  | succ t' ih =>
    intro Sk Sn hle
    exact ih _ _ (gsDualTourEps_mono hk hkn (gsPrimalTourEps_mono hk hkn hβ2 hβ180 hle).2.2).2.2

private theorem applyStage_mono {k n : Nat} (hk : 2 ≤ k) (hkn : k ≤ n)
    {st : OuterStage} (hst : st.valid) {Sk Sn : List Nat}
    (hle : ∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) :
    ∀ r ≤ k, (applyStage k Sk st).getD r 0 ≤ (applyStage n Sn st).getD r 0 := by
  cases st with
  | primal β tours epsP => exact runPrimalTours_mono hk hkn hst.1 hst.2 tours Sk Sn hle
  | dual β tours epsD => exact runDualTours_mono hk hkn tours Sk Sn hle
  | sd β tours epsP epsD => exact runSDTours_mono hk hkn hst.1 hst.2 tours Sk Sn hle

/-- **Master Staged Schedule Monotonicity (`2 ≤ k ≤ n`):**
    Covers progressive pre-tours (`52 → 96 → 125 → β`), outer Self-Dual BKZ, and arbitrary mixes! -/
theorem gsSchedUQ24_180_mono_k {k n : Nat} {stages : List OuterStage}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hval : ∀ st ∈ stages, st.valid) :
    ∀ r ≤ k, (gsSchedUQ24_180 k stages).getD r 0 ≤ (gsSchedUQ24_180 n stages).getD r 0 := by
  unfold gsSchedUQ24_180
  have hfold : ∀ (l : List OuterStage) (Sk Sn : List Nat),
      (∀ st ∈ l, st.valid) →
      (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (l.foldl (applyStage k) Sk).getD r 0 ≤ (l.foldl (applyStage n) Sn).getD r 0 := by
    intro l
    induction l with
    | nil => intro Sk Sn _ hle; exact hle
    | cons st rest ih =>
      intro Sk Sn hv hle
      exact ih _ _ (fun s hs => hv s (List.mem_cons_of_mem st hs))
        (applyStage_mono hk hkn (hv st (List.mem_cons_self ..)) hle)
  exact hfold stages (gsInitList180 k) (gsInitList180 n) hval (gsInitList180_mono_local hkn)

/-- Drop-in `W6HermiteDim1024` all-`k ≤ n` squared Hermite bound for ANY staged schedule! -/
theorem gs_sched_hermite_sq_bound {n gammaNum gammaDen : Nat} {stages : List OuterStage}
    (hval : ∀ st ∈ stages, st.valid) (_hden : 0 < gammaDen)
    (hchk : expMulCheckNat 1 ((gsSchedUQ24_180 n stages).getD 1 0) D24
      (gammaNum * gammaNum) (gammaDen * gammaDen) = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      Real.exp (((gsSchedUQ24_180 k stages).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro k hk hkn
  have hmono := gsSchedUQ24_180_mono_k hk hkn hval 1 (by omega)
  have hexp_le : Real.exp (((gsSchedUQ24_180 k stages).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
      Real.exp (((gsSchedUQ24_180 n stages).getD 1 0 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at hmain
  have hsq : ((gammaNum : ℝ) * (gammaNum : ℝ)) / ((gammaDen : ℝ) * (gammaDen : ℝ)) =
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by ring
  rw [hsq] at hmain
  exact hexp_le.trans hmain

/-! ## Section 2: In-Place `blockPotR` AEPS Combinators (`Dual`, `Left`, `Right`) -/

/-- **AEPS `Dual` Combinator (`m = n - r`):**
    The dual normalized log-potential at rank `n - r` (`ln(D(a + r) / D(a + n)) - ((n - r) / n) * ln(D(a) / D(a + n))`)
    equals `blockPotR D a n r` identically! Thus `γ_primal(n, r) = γ_dual(n, n - r)^((n - r) / r)`. -/
theorem aeps_dual_blockPot {D : Nat → ℝ} {a n r : Nat} (hn : 1 ≤ n) (hr : r ≤ n)
    (hDa : 0 < D a) (hDr : 0 < D (a + r)) (hDn : 0 < D (a + n)) :
    Real.log (D (a + r) / D (a + n)) - (((n - r : Nat) : ℝ) / (n : ℝ)) * Real.log (D a / D (a + n)) =
      blockPotR D a n r := by
  unfold blockPotR
  rw [if_pos hr]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnr : ((n - r : Nat) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr
  have h1 : Real.log (D (a + r) / D (a + n)) =
      Real.log (D (a + r) / D a) - Real.log (D (a + n) / D a) := by
    rw [← Real.log_div (div_pos hDr hDa).ne' (div_pos hDn hDa).ne']
    congr 1; rw [div_div_div_cancel_right₀ hDa.ne']
  have h2 : Real.log (D a / D (a + n)) = -Real.log (D (a + n) / D a) := by
    rw [← Real.log_inv, inv_div]
  rw [h1, h2, hnr]
  field_simp [hn_pos.ne']; ring

/-- **AEPS `Left` Combinator (`1 ≤ r ≤ p ≤ n`, e.g., prefix shrinking `1024 → p → 1` or final `β_final` call):**
    Stage 1 on `[a, a + n)` yields `blockPotR D1 a n p ≤ U1`; Stage 2 unimodular on `[a, a + p)`
    (preserving `D(a), D(a + p), D(a + n)`) yields `blockPotR D2 a p r ≤ U2`.
    Then `blockPotR D2 a n r = blockPotR D2 a p r + (r / p) * blockPotR D1 a n p ≤ U2 + (r / p) * U1`! -/
theorem aeps_left_blockPot {D1 D2 : Nat → ℝ} {a n p r : Nat}
    (hp : 1 ≤ p) (hrp : r ≤ p) (hpn : p ≤ n)
    (hDa : 0 < D1 a) (hDp : 0 < D1 (a + p)) (hDr : 0 < D2 (a + r)) (hDn : 0 < D1 (a + n))
    (h0_eq : D2 a = D1 a) (hp_eq : D2 (a + p) = D1 (a + p)) (hn_eq : D2 (a + n) = D1 (a + n)) :
    blockPotR D2 a n r =
      blockPotR D2 a p r + ((r : ℝ) / (p : ℝ)) * blockPotR D1 a n p := by
  unfold blockPotR
  rw [if_pos (hrp.trans hpn), if_pos hrp, if_pos hpn, h0_eq, hp_eq, hn_eq]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hp_pos.ne', hn_pos.ne']; ring

/-- **AEPS `Right` Combinator (`1 ≤ p < r ≤ n`, projected suffix `[a + p, a + n)`):**
    Stage 1 on `[a, a + n)` yields `blockPotR D1 a n p ≤ U1`; Stage 2 unimodular on `[a + p, a + n)`
    (preserving `D(a), D(a + p), D(a + n)`) yields `blockPotR D2 (a + p) (n - p) (r - p) ≤ U2`.
    Then `blockPotR D2 a n r = ((n - r) / (n - p)) * blockPotR D1 a n p + blockPotR D2 (a + p) (n - p) (r - p)`! -/
theorem aeps_right_blockPot {D1 D2 : Nat → ℝ} {a n p r : Nat}
    (hpr : p ≤ r) (hrn : r ≤ n) (hpn : p < n)
    (hDa : 0 < D1 a) (hDp : 0 < D1 (a + p)) (hDr : 0 < D2 (a + r)) (hDn : 0 < D1 (a + n))
    (h0_eq : D2 a = D1 a) (hp_eq : D2 (a + p) = D1 (a + p)) (hn_eq : D2 (a + n) = D1 (a + n)) :
    blockPotR D2 a n r =
      (((n - r : Nat) : ℝ) / ((n - p : Nat) : ℝ)) * blockPotR D1 a n p +
      blockPotR D2 (a + p) (n - p) (r - p) := by
  unfold blockPotR
  rw [if_pos hrn, if_pos (by omega : p ≤ n), if_pos (by omega : r - p ≤ n - p),
      show a + p + (r - p) = a + r by omega,
      show a + p + (n - p) = a + n by omega,
      h0_eq, hp_eq, hn_eq]
  have hnp_pos : (0 : ℝ) < ((n - p : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log (D2 (a + r) / D1 (a + p)) =
      Real.log (D2 (a + r) / D1 a) - Real.log (D1 (a + p) / D1 a) := by
    rw [← Real.log_div (div_pos hDr hDa).ne' (div_pos hDp hDa).ne']
    congr 1; rw [div_div_div_cancel_right₀ hDa.ne']
  have h2 : Real.log (D1 (a + n) / D1 (a + p)) =
      Real.log (D1 (a + n) / D1 a) - Real.log (D1 (a + p) / D1 a) := by
    rw [← Real.log_div (div_pos hDn hDa).ne' (div_pos hDp hDa).ne']
    congr 1; rw [div_div_div_cancel_right₀ hDa.ne']
  have hnp_ne : (n : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ p))
  rw [h1, h2, Nat.cast_sub hrn, Nat.cast_sub (by omega : p ≤ n), Nat.cast_sub hpr]
  field_simp [hnp_ne, hn_pos.ne']; ring

/-- **All-`k ≤ n` Monotonicity for `Left` Prefix Shrinking (`n → p → 1`, incl. final `β_final` call):**
    If Stage 1 satisfies `U1(k, p) ≤ U1(n, p)` for `p ≤ k ≤ n` (with `0 ≤ U1(n, p)`), and Stage 2
    satisfies `U2(k) ≤ U2(p)` for `2 ≤ k ≤ p`, then running Stage 1 (when `k > p`) followed by
    Stage 2 on `[0, min k p)` achieves `g_out(1) ≤ U2(p) + (1 / p) * U1(n, p)` for ALL `2 ≤ k ≤ n`! -/
theorem aeps_left_mono_k {p n : Nat} {U1n U2p : ℝ}
    (hp : 1 ≤ p) (hU1_nn : 0 ≤ U1n)
    {k : Nat} (hk : 2 ≤ k) (hkn : k ≤ n)
    {g_out : ℝ}
    (hsmall : k ≤ p → g_out ≤ U2p)
    (hlarge : p < k → g_out ≤ U2p + (1 : ℝ) / (p : ℝ) * U1n) :
    g_out ≤ U2p + (1 : ℝ) / (p : ℝ) * U1n := by
  by_cases hkp : k ≤ p
  · have hnn : 0 ≤ (1 : ℝ) / (p : ℝ) * U1n := mul_nonneg (by positivity) hU1_nn
    linarith [hsmall hkp]
  · exact hlarge (by omega)

/-! ## Section 3: 100%-Sound Shrinking Causal Cone & 1-Level `AEPS Left` Closing Call (`#1350`) -/

/-- One shrinking causal-cone sweep: runs `min p (k - 1)` forward primal calls at blocksize `β`,
    updating `[1 .. min p (k - 1)]` while keeping `S[k] = 0` untouched! -/
def gsConeStep (k p β epsP : Nat) (S : List Nat) : List Nat :=
  gsPrimalPrefixEps k β (min p (k - 1)) epsP S

/-- Maximum index on `[0 .. n]` soundly proved after a cone sweep with cap `p`
    (full tour when `n - 1 ≤ p`, prefix `[0 .. p]` otherwise). -/
def coneValidTop (n p : Nat) : Nat :=
  if n - 1 ≤ p then n else p

/-- Soundness of one shrinking causal-cone sweep (`pPrev ≥ k ∨ p + β ≤ pPrev + 1`).
    Every step `i < min p (k - 1)` reads ONLY `g(i + β)` with `i + β ≤ min k pPrev` (or `g(k) = 0`),
    NEVER touching indices clobbered beyond `pPrev`! -/
theorem gsConeStep_sound {k p β epsP pPrev : Nat} (hk : 2 ≤ k) (hβ2 : 2 ≤ β)
    (hcausal : k ≤ pPrev ∨ p + β ≤ pPrev + 1)
    {S : List Nat} {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ min k pPrev, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg_k : g k = 0) (hg'_0 : g' 0 = 0) (hg'_k : g' k = 0)
    (hstep : ∀ i < min p (k - 1),
      let L := min β (k - i)
      g' (i + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) +
        ((lnGbCENat180 L + epsP : Nat) : ℝ) / (D24 : ℝ)) :
    ∀ r ≤ coneValidTop k p, g' r ≤ ((gsConeStep k p β epsP S).getD r 0 : ℝ) / (D24 : ℝ) := by
  have hm_le : min p (k - 1) ≤ k := by omega
  obtain ⟨hout_0, _, hout_rec⟩ := gsPrimalPrefixEps_spec (b_prev := β) (epsP := epsP) hm_le S
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hprefix : ∀ r ≤ min p (k - 1), g' r ≤ ((gsConeStep k p β epsP S).getD r 0 : ℝ) / (D24 : ℝ) := by
    intro r hr
    induction r with
    | zero => rw [hg'_0, show (gsConeStep k p β epsP S).getD 0 0 = 0 from hout_0]; simp
    | succ i ih =>
      have hi_lt : i < min p (k - 1) := by omega
      have hrec : (gsConeStep k p β epsP S).getD (i + 1) 0 =
          ((min β (k - i) - 1) * (gsConeStep k p β epsP S).getD i 0 +
            (if i + β < k then S.getD (i + β) 0 else 0) + min β (k - i) - 1) / min β (k - i) +
            lnGbCENat180 (min β (k - i)) + epsP := hout_rec i hi_lt
      have hst := hstep i hi_lt
      set L := min β (k - i)
      have hL_pos : 0 < L := by dsimp only [L]; omega
      have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hgtail : g (i + L) ≤ ((if i + β < k then S.getD (i + β) 0 else 0 : Nat) : ℝ) / (D24 : ℝ) := by
        by_cases hlt : i + β < k
        · simp only [hlt, ↓reduceIte]
          have hLeq : L = β := by dsimp only [L]; omega
          have hbound : i + β ≤ min k pPrev := by rcases hcausal with h1 | h2 <;> omega
          rw [hLeq]; exact hg_le (i + β) hbound
        · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div]
          have hLeq : i + L = k := by dsimp only [L]; omega
          rw [hLeq, hg_k]
      set a := (gsConeStep k p β epsP S).getD i 0
      set b := if i + β < k then S.getD (i + β) 0 else 0
      have hceil : (((L - 1 : Nat) : ℝ) * (a : ℝ) + (b : ℝ)) / (L : ℝ) ≤
          ((((L - 1) * a + b + L - 1) / L : Nat) : ℝ) := by
        rw [div_le_iff₀ hL_R]
        have hnat : (L - 1) * a + b ≤ (((L - 1) * a + b + L - 1) / L) * L := by
          have hdm := Nat.div_add_mod ((L - 1) * a + b + L - 1) L
          have hmod := Nat.mod_lt ((L - 1) * a + b + L - 1) hL_pos
          rw [Nat.mul_comm] at hdm; omega
        exact_mod_cast hnat
      have hm1 := mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg (Nat.cast_nonneg (L - 1)) hL_R.le)
      have hm2 := mul_le_mul_of_nonneg_left hgtail (div_nonneg (zero_le_one (α := ℝ)) hL_R.le)
      have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((a : ℝ) / (D24 : ℝ)) +
          (1 : ℝ) / (L : ℝ) * ((b : ℝ) / (D24 : ℝ)) =
          ((((L - 1 : Nat) : ℝ) * (a : ℝ) + (b : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
      have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
      dsimp only at hst
      rw [hrec]; push_cast at hst ⊢
      rw [add_div] at hst
      rw [add_div, add_div]
      linarith
  intro r hr
  unfold coneValidTop at hr
  by_cases hfull : k - 1 ≤ p
  · rw [if_pos hfull] at hr
    by_cases hrk : r = k
    · subst hrk; rw [hg'_k]; positivity
    · exact hprefix r (by omega)
  · rw [if_neg hfull] at hr
    exact hprefix r (by omega)

/-- Exact `2 ≤ k ≤ n` monotonicity of one shrinking causal-cone sweep! -/
theorem gsConeStep_mono {k n p β epsP pPrev : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    (hcausal : n ≤ pPrev ∨ p + β ≤ pPrev + 1)
    {Sk Sn : List Nat}
    (hSk_k : Sk.getD k 0 = 0)
    (hle : ∀ r ≤ min k pPrev, Sk.getD r 0 ≤ Sn.getD r 0) :
    (gsConeStep k p β epsP Sk).getD k 0 = 0 ∧
    ∀ r ≤ min k (coneValidTop n p),
      (gsConeStep k p β epsP Sk).getD r 0 ≤ (gsConeStep n p β epsP Sn).getD r 0 := by
  obtain ⟨hk0, hkpost, hkrec⟩ := gsPrimalPrefixEps_spec (s := k) (b_prev := β) (m := min p (k - 1)) (epsP := epsP) (by omega) Sk
  obtain ⟨hn0, _, hnrec⟩ := gsPrimalPrefixEps_spec (s := n) (b_prev := β) (m := min p (n - 1)) (epsP := epsP) (by omega) Sn
  have hk_end : (gsConeStep k p β epsP Sk).getD k 0 = 0 := by
    change (gsPrimalPrefixEps k β (min p (k - 1)) epsP Sk).getD k 0 = 0
    rw [hkpost k (by omega), hSk_k]
  refine ⟨hk_end, ?_⟩
  set Tk := gsConeStep k p β epsP Sk
  set Tn := gsConeStep n p β epsP Sn
  intro r hr
  induction r with
  | zero => rw [show Tk.getD 0 0 = 0 from hk0, show Tn.getD 0 0 = 0 from hn0]
  | succ i ih =>
    by_cases hik : i + 1 = k
    · subst hik; rw [hk_end]; exact Nat.zero_le _
    · have hi_k : i < min p (k - 1) := by unfold coneValidTop at hr; split_ifs at hr <;> omega
      have hi_n : i < min p (n - 1) := by omega
      have htk : Tk.getD (i + 1) 0 =
          ((min β (k - i) - 1) * Tk.getD i 0 + (if i + β < k then Sk.getD (i + β) 0 else 0) + min β (k - i) - 1) /
            min β (k - i) + lnGbCENat180 (min β (k - i)) + epsP := hkrec i hi_k
      have htn : Tn.getD (i + 1) 0 =
          ((min β (n - i) - 1) * Tn.getD i 0 + (if i + β < n then Sn.getD (i + β) 0 else 0) + min β (n - i) - 1) /
            min β (n - i) + lnGbCENat180 (min β (n - i)) + epsP := hnrec i hi_n
      rw [htk, htn]
      set Lk := min β (k - i)
      set Ln := min β (n - i)
      have hce : lnGbCENat180 Lk ≤ lnGbCENat180 Ln := lnGbCENat180_mono (by omega) (by omega) (by omega)
      have hprev : Tk.getD i 0 ≤ Tn.getD i 0 := ih (by omega)
      have hdiv : ((Lk - 1) * Tk.getD i 0 + (if i + β < k then Sk.getD (i + β) 0 else 0) + Lk - 1) / Lk ≤
                  ((Ln - 1) * Tn.getD i 0 + (if i + β < n then Sn.getD (i + β) 0 else 0) + Ln - 1) / Ln := by
        by_cases hlt_k : i + β < k
        · have hlt_n : i + β < n := by omega
          have hLeq : Lk = Ln := by dsimp only [Lk, Ln]; omega
          rw [hLeq]; simp only [hlt_k, hlt_n, ↓reduceIte]
          have htail : Sk.getD (i + β) 0 ≤ Sn.getD (i + β) 0 := hle (i + β) (by rcases hcausal with h1 | h2 <;> omega)
          exact Nat.div_le_div_right (by have := Nat.mul_le_mul_left (Ln - 1) hprev; omega)
        · simp only [hlt_k, ↓reduceIte, Nat.add_zero]
          have hLk_pos : 0 < Lk := by dsimp only [Lk]; omega
          have hLn_pos : 0 < Ln := by dsimp only [Ln]; omega
          have hLkLn : Lk ≤ Ln := by dsimp only [Lk, Ln]; omega
          set A := Tk.getD i 0
          set B := Tn.getD i 0
          set q := ((Lk - 1) * A + Lk - 1) / Lk
          have hq_le : q * Lk ≤ (Lk - 1) * A + Lk - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
          have hqA : q ≤ A := by
            have h1 : 1 ≤ (Lk - 1) * A + Lk := by omega
            have hlt : (Lk - 1) * A + Lk - 1 < (A + 1) * Lk := by zify [h1, hLk_pos]; nlinarith
            have hlt' : (Lk - 1) * A + Lk - 1 < Lk * (A + 1) := by rw [Nat.mul_comm Lk (A + 1)]; exact hlt
            have : q < A + 1 := Nat.div_lt_of_lt_mul hlt'
            omega
          have hqLn : q * Ln ≤ (Ln - 1) * B + Ln - 1 := by
            have hsplit : q * Ln = q * (Ln - Lk) + q * Lk := by rw [← Nat.mul_add, Nat.sub_add_cancel hLkLn]
            have hm1 : q * (Ln - Lk) ≤ A * (Ln - Lk) := Nat.mul_le_mul_right _ hqA
            have hm2 : A * (Ln - Lk) + (Lk - 1) * A = (Ln - 1) * A := by zify [hLkLn, hLk_pos, hLn_pos]; ring
            have hm3 : (Ln - 1) * A ≤ (Ln - 1) * B := Nat.mul_le_mul_left _ hprev
            omega
          exact ((Nat.le_div_iff_mul_le hLn_pos).mpr hqLn).trans (Nat.div_le_div_right (by omega))
      omega

/-- One cone sweep specification `(p, β, epsP)`. -/
structure ConeSweep where
  p    : Nat
  β    : Nat
  epsP : Nat
  deriving DecidableEq, Repr

/-- Check causal validity of a shrinking cone list starting from `pPrev` on dimension `n`. -/
def coneValidList (n : Nat) : Nat → List ConeSweep → Prop
  | _, [] => True
  | pPrev, c :: rest =>
    (2 ≤ c.β ∧ c.β ≤ 180) ∧ (n ≤ pPrev ∨ c.p + c.β ≤ pPrev + 1) ∧
    coneValidList n (coneValidTop n c.p) rest

def coneEndTop (n : Nat) : Nat → List ConeSweep → Nat
  | pPrev, [] => pPrev
  | _, c :: rest => coneEndTop n (coneValidTop n c.p) rest

def runCone (k : Nat) (cone : List ConeSweep) (S : List Nat) : List Nat :=
  cone.foldl (fun cur c => gsConeStep k c.p c.β c.epsP cur) S

/-- Multi-sweep shrinking causal-cone monotonicity (`2 ≤ k ≤ n`)! -/
theorem runCone_mono_k {k n pPrev : Nat} {cone : List ConeSweep}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hval : coneValidList n pPrev cone)
    {Sk Sn : List Nat} (hSk_k : Sk.getD k 0 = 0)
    (hle : ∀ r ≤ min k pPrev, Sk.getD r 0 ≤ Sn.getD r 0) :
    (runCone k cone Sk).getD k 0 = 0 ∧
    ∀ r ≤ min k (coneEndTop n pPrev cone),
      (runCone k cone Sk).getD r 0 ≤ (runCone n cone Sn).getD r 0 := by
  induction cone generalizing pPrev Sk Sn with
  | nil => exact ⟨hSk_k, hle⟩
  | cons c rest ih =>
    obtain ⟨⟨hβ2, hβ180⟩, hcausal, hrest⟩ := hval
    obtain ⟨hSk', hle'⟩ := gsConeStep_mono hk hkn hβ2 hβ180 hcausal hSk_k hle
    exact ih hrest hSk' hle'

/-- **1-Level `AEPS Left` Closing Call `[0, min dFin k)`:**
    Evaluates `ceil(S[L] / L) + lnGbHiLit180 L + epsClose` where `L = min dFin k`. -/
def gsClosingVal (k dFin epsClose : Nat) (S : List Nat) : Nat :=
  let L := fastMin dFin k
  (S.getD L 0 + L - 1) / L + lnGbHiLit180 L + epsClose

theorem gsClosingVal_mono_k {k n dFin epsClose pEnd : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hd2 : 2 ≤ dFin) (hd180 : dFin ≤ 180) (hdp : dFin ≤ pEnd)
    {Sk Sn : List Nat} (hSk_k : Sk.getD k 0 = 0)
    (hle : ∀ r ≤ min k pEnd, Sk.getD r 0 ≤ Sn.getD r 0) :
    gsClosingVal k dFin epsClose Sk ≤ gsClosingVal n dFin epsClose Sn := by
  unfold gsClosingVal; dsimp only
  rw [fastMin_eq, fastMin_eq, lnGbHiLit180_eq_all, lnGbHiLit180_eq_all]
  have hce : lnGbCENat180 (min dFin k) ≤ lnGbCENat180 (min dFin n) :=
    lnGbCENat180_mono (by omega) (by omega) (by omega)
  by_cases hkd : k ≤ dFin
  · have hm1 : min dFin k = k := by omega
    rw [hm1] at hce ⊢
    rw [hSk_k, Nat.zero_add, Nat.div_eq_of_lt (by omega : k - 1 < k), Nat.zero_add]
    exact Nat.add_le_add_right (Nat.le_trans hce (Nat.le_add_left _ _)) epsClose
  · have hm1 : min dFin k = dFin := by omega
    have hm2 : min dFin n = dFin := by omega
    rw [hm1, hm2]
    have hsd : Sk.getD dFin 0 ≤ Sn.getD dFin 0 := hle dFin (by omega)
    have hdiv := Nat.div_le_div_right (c := dFin) (by omega : Sk.getD dFin 0 + dFin - 1 ≤ Sn.getD dFin 0 + dFin - 1)
    omega

/-- Helper: `gsSchedUQ24_180 k stages` always has entry `k` equal to `0` (`k ≥ 2`). -/
theorem gsSchedUQ24_180_getD_k {k : Nat} (hk : 2 ≤ k) (stages : List OuterStage) :
    (gsSchedUQ24_180 k stages).getD k 0 = 0 := by
  unfold gsSchedUQ24_180
  have hinit : (gsInitList180 k).getD k 0 = 0 := by
    unfold gsInitList180
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : k < k + 1)]
    simp [Nat.sub_self]
  have hpres : ∀ (l : List OuterStage) (S : List Nat), S.getD k 0 = 0 →
      (l.foldl (applyStage k) S).getD k 0 = 0 := by
    intro l
    induction l with
    | nil => intro S hS; exact hS
    | cons st rest ih =>
      intro S hS
      apply ih
      cases st with
      | primal β tours epsP =>
        induction tours generalizing S with
        | zero => exact hS
        | succ t' iht => exact iht _ (gsPrimalTourEps_getD_s (by omega) S)
      | dual β tours epsD =>
        induction tours generalizing S with
        | zero => exact hS
        | succ t' iht => exact iht _ (gsDualTourEps_getD_s (by omega) S)
      | sd β tours epsP epsD =>
        induction tours generalizing S with
        | zero => exact hS
        | succ t' iht => exact iht _ (gsDualTourEps_getD_s (by omega) _)
  exact hpres stages (gsInitList180 k) hinit

/-- **Master Hero Schedule All-`k ≤ n` Bound (`Pre-tours + Main Tours + Shrinking Cone + Closing Call`):**
    ONE single `decide +kernel` call on `n = 1024` proves `∀ k, 2 ≤ k ≤ 1024` for the complete
    Path A or Path B Hero schedule! -/
theorem gs_cone_closing_hermite_sq_bound {n dFin epsClose gammaNum gammaDen : Nat}
    {stages : List OuterStage} {cone : List ConeSweep}
    (hval : ∀ st ∈ stages, st.valid)
    (hcone : coneValidList n n cone)
    (hd2 : 2 ≤ dFin) (hd180 : dFin ≤ 180)
    (hdp : dFin ≤ coneEndTop n n cone)
    (_hden : 0 < gammaDen)
    (hchk : expMulCheckNat 1
      (gsClosingVal n dFin epsClose (runCone n cone (gsSchedUQ24_180 n stages))) D24
      (gammaNum * gammaNum) (gammaDen * gammaDen) = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      Real.exp ((gsClosingVal k dFin epsClose (runCone k cone (gsSchedUQ24_180 k stages)) : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro k hk hkn
  have hsched := gsSchedUQ24_180_mono_k hk hkn hval
  have hSk0 := gsSchedUQ24_180_getD_k hk stages
  have ⟨hCone0, hConeMono⟩ := runCone_mono_k hk hkn hcone hSk0 (fun r hr => hsched r (by omega))
  have hmono := gsClosingVal_mono_k (epsClose := epsClose) hk hkn hd2 hd180 hdp hCone0 hConeMono
  have hexp_le : Real.exp ((gsClosingVal k dFin epsClose (runCone k cone (gsSchedUQ24_180 k stages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((gsClosingVal n dFin epsClose (runCone n cone (gsSchedUQ24_180 n stages)) : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at hmain
  have hsq : ((gammaNum : ℝ) * (gammaNum : ℝ)) / ((gammaDen : ℝ) * (gammaDen : ℝ)) =
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by ring
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms gsSchedUQ24_180_mono_k
#print axioms gs_sched_hermite_sq_bound
#print axioms aeps_dual_blockPot
#print axioms aeps_left_blockPot
#print axioms aeps_right_blockPot
#print axioms aeps_left_mono_k
#print axioms gsConeStep_sound
#print axioms gsConeStep_mono
#print axioms runCone_mono_k
#print axioms gsClosingVal_mono_k
#print axioms gs_cone_closing_hermite_sq_bound


/-! ## Section 4: Fast Kernel Evaluators (`runPrimalTours_eq_raw`, `gsConeStep_eq_raw`)

Exact definitional-arithmetic accelerations that hoist `lnGbHiLit180` out of the `O(k)` tour/cone
loops, eliminate `O(k^2)` `List.getD` in `gsConeStep`, and bypass `HAdd`/`HMul`/`HDiv` typeclass
wrappers inside kernel `decide +kernel` checks. Zero changes to any public specification. -/

def mkTailCRaw (epsP : Nat) : Nat → List Nat
  | 0 => []
  | 1 => []
  | L + 2 => Nat.add (lnGbHiLit180 (L + 2)) epsP :: mkTailCRaw epsP (L + 1)

def gsBulkRaw (b b1 cBulk : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | Nat.succ rem, t :: ts, prev :: rest =>
    gsBulkRaw b b1 cBulk rem ts
      (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul b1 prev) t) b1) b) cBulk :: prev :: rest)
  | Nat.succ rem, [], prev :: rest =>
    gsBulkRaw b b1 cBulk rem []
      (Nat.add (Nat.div (Nat.add (Nat.mul b1 prev) b1) b) cBulk :: prev :: rest)
  | Nat.succ _, _, [] => []

def gsTailRaw : Nat → List Nat → List Nat → List Nat
  | _, [], acc => List.reverseAux (0 :: acc) []
  | L, c :: cs, prev :: rest =>
    let l1 := Nat.sub L 1
    gsTailRaw l1 cs
      (Nat.add (Nat.div (Nat.add (Nat.mul l1 prev) l1) L) c :: prev :: rest)
  | _, _ :: _, [] => []

def gsTourRaw (s_sub_b b b1 cBulk : Nat) (tailC S : List Nat) : List Nat :=
  gsTailRaw b tailC (gsBulkRaw b b1 cBulk s_sub_b (S.drop b) [0])

def runToursRaw (s_sub_b b b1 cBulk : Nat) (tailC : List Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | Nat.succ t, S => runToursRaw s_sub_b b b1 cBulk tailC t (gsTourRaw s_sub_b b b1 cBulk tailC S)

def gsConeStepRaw (p b b1 cBulk : Nat) (S : List Nat) : List Nat :=
  List.reverseAux (gsBulkRaw b b1 cBulk p (S.drop b) [0]) [] ++ S.drop (p + 1)

private theorem gsPrimalTourEpsAux_eq_tail (s b epsP : Nat) :
    ∀ (L i prev : Nat) (tail rest : List Nat),
      1 ≤ L → L ≤ b → i + L = s →
      gsPrimalTourEpsAux s b epsP (L - 1) i prev tail (prev :: rest) =
        gsTailRaw L (mkTailCRaw epsP L) (prev :: rest)
  | 0, _, _, _, _, hL, _, _ => by omega
  | 1, _, _, _, _, _, _, _ => by
    simp only [Nat.sub_self, gsPrimalTourEpsAux, mkTailCRaw, gsTailRaw]; rfl
  | L' + 2, i, prev, tail, rest, _, hLb, hiL => by
    have hsub : L' + 2 - 1 = (L' + 1) := by omega
    rw [hsub]
    unfold gsPrimalTourEpsAux; dsimp only
    have hblt : Nat.blt (i + b) s = false := by
      cases h : Nat.blt (i + b) s with | false => rfl | true => rw [Nat.blt_eq] at h; omega
    have hfm : fastMin b (s - i) = L' + 2 := by
      rw [fastMin_eq]; omega
    rw [hblt, hfm]
    dsimp only
    have hval_eq :
        ((L' + 2 - 1) * prev + 0 + (L' + 2) - 1) / (L' + 2) + lnGbHiLit180 (L' + 2) + epsP =
        Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub (L' + 2) 1) prev) (Nat.sub (L' + 2) 1)) (L' + 2))
          (Nat.add (lnGbHiLit180 (L' + 2)) epsP) := by
      change ((L' + 1) * prev + 0 + (L' + 2) - 1) / (L' + 2) + lnGbHiLit180 (L' + 2) + epsP =
        ((L' + 1) * prev + (L' + 1)) / (L' + 2) + (lnGbHiLit180 (L' + 2) + epsP)
      have hnum : (L' + 1) * prev + 0 + (L' + 2) - 1 = (L' + 1) * prev + (L' + 1) := by omega
      rw [hnum, Nat.add_assoc]
    rw [hval_eq]
    unfold mkTailCRaw gsTailRaw; dsimp only
    have hih := gsPrimalTourEpsAux_eq_tail s b epsP (L' + 1) (i + 1)
      (Nat.add (Nat.div (Nat.add (Nat.mul (Nat.sub (L' + 2) 1) prev) (Nat.sub (L' + 2) 1)) (L' + 2))
        (Nat.add (lnGbHiLit180 (L' + 2)) epsP))
      tail (prev :: rest) (by omega) (by omega) (by omega)
    simpa only [Nat.sub_eq, Nat.add_sub_cancel] using hih.trans (by congr 1)

private theorem gsPrimalTourEpsAux_eq_bulk (s b epsP : Nat) (hb : 1 ≤ b) :
    ∀ (n i prev : Nat) (tail rest : List Nat),
      i + n + b = s →
      gsPrimalTourEpsAux s b epsP (n + (b - 1)) i prev tail (prev :: rest) =
        gsTailRaw b (mkTailCRaw epsP b) (gsBulkRaw b (b - 1) (lnGbHiLit180 b + epsP) n tail (prev :: rest))
  | 0, i, prev, tail, rest, hin => by
    simp only [Nat.zero_add, gsBulkRaw]
    exact gsPrimalTourEpsAux_eq_tail s b epsP b i prev tail rest hb (Nat.le_refl b) (by omega)
  | n' + 1, i, prev, tail, rest, hin => by
    have hsucc : n' + 1 + (b - 1) = (n' + (b - 1)) + 1 := by omega
    rw [hsucc]
    unfold gsPrimalTourEpsAux; dsimp only
    have hblt : Nat.blt (i + b) s = true := by
      rw [Nat.blt_eq]; omega
    have hfm : fastMin b (s - i) = b := by
      rw [fastMin_eq]; omega
    rw [hblt, hfm]
    dsimp only
    cases tail with
    | nil =>
      simp only [List.headD_nil, List.drop_nil, gsBulkRaw]
      have hval : ((b - 1) * prev + 0 + b - 1) / b + lnGbHiLit180 b + epsP =
          Nat.add (Nat.div (Nat.add (Nat.mul (b - 1) prev) (b - 1)) b) (lnGbHiLit180 b + epsP) := by
        change ((b - 1) * prev + 0 + b - 1) / b + lnGbHiLit180 b + epsP =
          ((b - 1) * prev + (b - 1)) / b + (lnGbHiLit180 b + epsP)
        have hnum : (b - 1) * prev + 0 + b - 1 = (b - 1) * prev + (b - 1) := by omega
        rw [hnum, Nat.add_assoc]
      rw [hval]
      exact gsPrimalTourEpsAux_eq_bulk s b epsP hb n' (i + 1) _ [] (prev :: rest) (by omega)
    | cons t ts =>
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, gsBulkRaw]
      have hval : ((b - 1) * prev + t + b - 1) / b + lnGbHiLit180 b + epsP =
          Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (b - 1) prev) t) (b - 1)) b) (lnGbHiLit180 b + epsP) := by
        change ((b - 1) * prev + t + b - 1) / b + lnGbHiLit180 b + epsP =
          ((b - 1) * prev + t + (b - 1)) / b + (lnGbHiLit180 b + epsP)
        have hnum : (b - 1) * prev + t + b - 1 = (b - 1) * prev + t + (b - 1) := by omega
        rw [hnum, Nat.add_assoc]
      rw [hval]
      exact gsPrimalTourEpsAux_eq_bulk s b epsP hb n' (i + 1) _ ts (prev :: rest) (by omega)

theorem gsPrimalTourEps_eq_raw {s b epsP s_sub_b b1 cBulk : Nat} {tailC : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b)
    (S : List Nat) :
    gsPrimalTourEps s b epsP S = gsTourRaw s_sub_b b b1 cBulk tailC S := by
  subst hsb; subst hb1; subst hc; subst ht
  unfold gsPrimalTourEps gsTourRaw
  have hrem : s - 1 = (s - b) + (b - 1) := by omega
  rw [hrem]
  exact gsPrimalTourEpsAux_eq_bulk s b epsP hb (s - b) 0 0 (S.drop b) [] (by omega)

theorem runPrimalTours_eq_raw {s b epsP s_sub_b b1 cBulk : Nat} {tailC : List Nat}
    (hb : 1 ≤ b) (hbs : b ≤ s)
    (hsb : s_sub_b = s - b) (hb1 : b1 = b - 1)
    (hc : cBulk = lnGbHiLit180 b + epsP) (ht : tailC = mkTailCRaw epsP b) :
    ∀ (t : Nat) (S : List Nat),
      runPrimalTours s b epsP t S = runToursRaw s_sub_b b b1 cBulk tailC t S
  | 0, _ => rfl
  | t + 1, S => by
    unfold runPrimalTours runToursRaw
    rw [gsPrimalTourEps_eq_raw hb hbs hsb hb1 hc ht S]
    exact runPrimalTours_eq_raw hb hbs hsb hb1 hc ht t _

private theorem list_drop_head_tail (S : List Nat) (j : Nat) :
    (S.drop j = [] ∧ S.getD j 0 = 0 ∧ S.drop (j + 1) = []) ∨
    (∃ t ts, S.drop j = t :: ts ∧ S.getD j 0 = t ∧ S.drop (j + 1) = ts) := by
  by_cases hj : j < S.length
  · right
    refine ⟨S[j], S.drop (j + 1), List.drop_eq_getElem_cons hj, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  · left
    refine ⟨List.drop_eq_nil_of_le (by omega), ?_, List.drop_eq_nil_of_le (by omega)⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem gsPrimalPrefixEpsAux_eq_bulk (k b epsP : Nat) (hb : 1 ≤ b) (S : List Nat) :
    ∀ (rem i prev : Nat) (rest : List Nat),
      i + rem + b ≤ k →
      (prev :: rest).length = i + 1 →
      gsPrimalPrefixEpsAux k b epsP S rem i prev (prev :: rest) =
        List.reverseAux (gsBulkRaw b (b - 1) (lnGbHiLit180 b + epsP) rem (S.drop (i + b)) (prev :: rest)) [] ++
          S.drop (i + rem + 1)
  | 0, i, prev, rest, _, hlen => by
    simp only [gsPrimalPrefixEpsAux, gsBulkRaw, hlen, Nat.add_zero]; rfl
  | rem' + 1, i, prev, rest, hib, hlen => by
    unfold gsPrimalPrefixEpsAux; dsimp only
    have hlt : i + b < k := by omega
    have hfm : fastMin b (k - i) = b := by
      rw [fastMin_eq]; omega
    simp only [hlt, ↓reduceIte, hfm]
    rcases list_drop_head_tail S (i + b) with ⟨hdrop, hget, hdrop1⟩ | ⟨t, ts, hdrop, hget, hdrop1⟩
    · rw [hdrop, hget]; unfold gsBulkRaw
      have hval : ((b - 1) * prev + 0 + b - 1) / b + lnGbHiLit180 b + epsP =
          Nat.add (Nat.div (Nat.add (Nat.mul (b - 1) prev) (b - 1)) b) (lnGbHiLit180 b + epsP) := by
        change ((b - 1) * prev + 0 + b - 1) / b + lnGbHiLit180 b + epsP =
          ((b - 1) * prev + (b - 1)) / b + (lnGbHiLit180 b + epsP)
        have hnum : (b - 1) * prev + 0 + b - 1 = (b - 1) * prev + (b - 1) := by omega
        rw [hnum, Nat.add_assoc]
      rw [hval]
      have hih := gsPrimalPrefixEpsAux_eq_bulk k b epsP hb S rem' (i + 1) (Nat.add (Nat.div (Nat.add (Nat.mul (b - 1) prev) (b - 1)) b) (lnGbHiLit180 b + epsP)) (prev :: rest) (by omega) (by simp [hlen])
      have hidx : i + 1 + b = (i + b) + 1 := by omega
      have hidx2 : i + 1 + rem' + 1 = i + (rem' + 1) + 1 := by omega
      rw [hidx, hdrop1, hidx2] at hih
      exact hih
    · rw [hdrop, hget]; unfold gsBulkRaw
      have hval : ((b - 1) * prev + t + b - 1) / b + lnGbHiLit180 b + epsP =
          Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (b - 1) prev) t) (b - 1)) b) (lnGbHiLit180 b + epsP) := by
        change ((b - 1) * prev + t + b - 1) / b + lnGbHiLit180 b + epsP =
          ((b - 1) * prev + t + (b - 1)) / b + (lnGbHiLit180 b + epsP)
        have hnum : (b - 1) * prev + t + b - 1 = (b - 1) * prev + t + (b - 1) := by omega
        rw [hnum, Nat.add_assoc]
      rw [hval]
      have hih := gsPrimalPrefixEpsAux_eq_bulk k b epsP hb S rem' (i + 1) (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (b - 1) prev) t) (b - 1)) b) (lnGbHiLit180 b + epsP)) (prev :: rest) (by omega) (by simp [hlen])
      have hidx : i + 1 + b = (i + b) + 1 := by omega
      have hidx2 : i + 1 + rem' + 1 = i + (rem' + 1) + 1 := by omega
      rw [hidx, hdrop1, hidx2] at hih
      exact hih

theorem gsConeStep_eq_raw {k p b epsP b1 cBulk : Nat}
    (hb : 1 ≤ b) (hpb : p + b ≤ k)
    (hb1 : b1 = b - 1) (hc : cBulk = lnGbHiLit180 b + epsP)
    (S : List Nat) :
    gsConeStep k p b epsP S = gsConeStepRaw p b b1 cBulk S := by
  subst hb1; subst hc
  unfold gsConeStep gsPrimalPrefixEps gsConeStepRaw
  have hmin : min p (k - 1) = p := by omega
  rw [hmin]
  have h := gsPrimalPrefixEpsAux_eq_bulk k b epsP hb S p 0 0 [] (by omega) rfl
  simpa only [Nat.zero_add] using h

#print axioms runPrimalTours_eq_raw
#print axioms gsConeStep_eq_raw

end HermiteSVP.W14.OuterSched
