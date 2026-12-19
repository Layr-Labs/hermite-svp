import Submission.BkzMath.CohnElkiesBounds
import Submission.BkzMath.CohnElkiesData5
import Submission.BkzMath.CohnElkiesData6
import Submission.Bkz.BkzChernoff

/-!
# Exact SVP-64 Mathematical Core: Poisson Scaling, Cohn–Elkies (`d = 2..64`), and Harder–Narasimhan DP

Establishes the four standalone mathematical pillars for Harder–Narasimhan + finite-tour `BKZ-β₀`
followed by exact SVP enumeration on `[0, r)` (`r ≤ 64`, `γ ≤ 2.9583`, `W ≪ 2^256`):
1. `theta3_scale_le`: For every `c > 0` and `x : ℝ`,
   `theta3 (c * Real.exp (-x)) ≤ theta3 c * Real.exp (max x 0 / 2)`.
2. `ce_upperTriangular_64`: Extends Cohn–Elkies upper-triangular Hermite constant certificates
   across all dimensions `2 ≤ d ≤ 64`, with `max_{1 ≤ d ≤ 64} γ_d ≤ 875099 / 100000 < (29583 / 10000)^2`.
3. `hnBkzSumPos_le`: Exact backward-induction DP bounding `∑_{i=0}^{r-1} max (y 0 - y i) 0`
   for any `δ = 99/100`-LLL basis satisfying `-2 ln 2 ≤ g(m) ≤ u(m)` for all `0 ≤ m ≤ r`.
4. `gsIterHN` / `hnDpNat`: Pure-`Nat` (`2^24`-scaled) verifier certifying `hnDpNat r (gsIterHN r 40 6) ≤ 4070863223`
   across all `2 ≤ r ≤ 64` by `decide`, strictly in `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace HermiteSVP.Bkz.SvpBound

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.CohnElkiesData

/-! ## Section 1: Exact Poisson Scaling Theorem for `theta3` -/

private lemma summable_theta3 {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | m
      · simp
      · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa only [Int.cast_natCast] using hnat, ?_⟩
  simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat

theorem theta3_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : theta3 b ≤ theta3 a := by
  unfold theta3
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine (summable_theta3 hb).tsum_le_tsum (fun n => ?_) (summable_theta3 ha)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (n : ℝ)]

/-- **Exact Poisson Scaling Theorem**:
For every `c > 0` and every `x : ℝ`,
`theta3 (c * Real.exp (-x)) ≤ theta3 c * Real.exp (max x 0 / 2)`. -/
theorem theta3_scale_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    theta3 (c * Real.exp (-x)) ≤ theta3 c * Real.exp (max x 0 / 2) := by
  by_cases hx : x ≤ 0
  · have hmax : max x 0 = 0 := max_eq_right hx
    rw [hmax, zero_div, Real.exp_zero, mul_one]
    have hge : c ≤ c * Real.exp (-x) := by
      have h1 : (1 : ℝ) ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
      nlinarith
    exact theta3_anti hc hge
  · push Not at hx
    have hmax : max x 0 = x := max_eq_left hx.le
    rw [hmax]
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
    have ha_pos : 0 < c * Real.exp (-x) := mul_pos hc hexp_pos
    rw [theta3_eq_dual ha_pos, theta3_eq_dual hc]
    have hsqrt_eq : Real.sqrt (Real.pi / (c * Real.exp (-x))) =
        Real.sqrt (Real.pi / c) * Real.exp (x / 2) := by
      have h1 : Real.pi / (c * Real.exp (-x)) = (Real.pi / c) * (Real.exp (x / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add, show x / 2 + x / 2 = x by ring, Real.exp_neg]
        field_simp [hc.ne', (Real.exp_pos x).ne']
      rw [h1, Real.sqrt_mul (div_pos Real.pi_pos hc).le, Real.sqrt_sq (Real.exp_pos _).le]
    have hdual_ge : Real.pi ^ 2 / c ≤ Real.pi ^ 2 / (c * Real.exp (-x)) := by
      have hle : c * Real.exp (-x) ≤ c := by
        have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg Real.pi) ha_pos hle
    have hth_le : theta3 (Real.pi ^ 2 / (c * Real.exp (-x))) ≤ theta3 (Real.pi ^ 2 / c) :=
      theta3_anti (div_pos (sq_pos_of_pos Real.pi_pos) hc) hdual_ge
    rw [hsqrt_eq]
    have hnn : 0 ≤ Real.sqrt (Real.pi / c) * Real.exp (x / 2) := by positivity
    calc Real.sqrt (Real.pi / c) * Real.exp (x / 2) * theta3 (Real.pi ^ 2 / (c * Real.exp (-x)))
        ≤ Real.sqrt (Real.pi / c) * Real.exp (x / 2) * theta3 (Real.pi ^ 2 / c) :=
          mul_le_mul_of_nonneg_left hth_le hnn
      _ = Real.sqrt (Real.pi / c) * theta3 (Real.pi ^ 2 / c) * Real.exp (x / 2) := by ring

/-- Explicit rational upper bound `theta3 5 ≤ 1014 / 1000` (`exp 5 ≥ 148`, `2 / 147 < 14 / 1000`). -/
theorem theta3_five_le : theta3 5 ≤ (1014 : ℝ) / 1000 := by
  have h1 := theta3_le_geom (a := (5 : ℝ)) (by norm_num)
  have he5 : (148 : ℝ) ≤ Real.exp 5 := by
    have hlow := expLowerRat_le_exp (x := (5 : Rat)) (by norm_num) 15
    have hval : (148 : Rat) ≤ expLowerRat 15 5 := by
      unfold expLowerRat; norm_num [Finset.sum_range_succ, Nat.factorial]
    have hvalR : (148 : ℝ) ≤ (expLowerRat 15 5 : ℝ) := by exact_mod_cast hval
    have hlow' : (expLowerRat 15 5 : ℝ) ≤ Real.exp 5 := by simpa using hlow
    exact hvalR.trans hlow'
  have hdiv : 2 / (Real.exp 5 - 1) ≤ (14 : ℝ) / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-! ## Section 2: Cohn–Elkies Bounds Extended to `d = 2..64` -/

def gammaBarCE64Num : Nat → Nat
  | d =>
    if d ≤ 49 then gammaBarCENum d
    else match d with
      | 50 => 711676 | 51 => 719250 | 52 => 732706 | 53 => 744039 | 54 => 755877
      | 55 => 768291 | 56 => 778044 | 57 => 792750 | 58 => 802683 | 59 => 824592
      | 60 => 827540 | 61 => 839085 | 62 => 851047 | 63 => 863713 | 64 => 875099
      | _ => 0

def gammaBarRatCE64 (d : Nat) : Rat :=
  (gammaBarCE64Num d : Rat) / 100000

theorem gammaBarCE64Num_le_64 :
    ∀ d, 1 ≤ d → d ≤ 64 → gammaBarCE64Num d ≤ 875099 := by
  have hall : (List.range 65).all (fun d => if 1 ≤ d then decide (gammaBarCE64Num d ≤ 875099) else true) = true := by
    decide
  intro d hd1 hd64
  have h := List.all_eq_true.mp hall d (List.mem_range.mpr (by omega))
  simp only [hd1, ↓reduceIte] at h
  exact of_decide_eq_true h

theorem gammaBarRatCE64_le_sq {d : Nat} (hd1 : 1 ≤ d) (hd64 : d ≤ 64) :
    (gammaBarRatCE64 d : ℝ) ≤ ((29583 : ℝ) / 10000) ^ 2 := by
  have hle : gammaBarCE64Num d ≤ 875099 := gammaBarCE64Num_le_64 d hd1 hd64
  have hleR : (gammaBarCE64Num d : ℝ) ≤ 875099 := by exact_mod_cast hle
  unfold gammaBarRatCE64
  push_cast
  linarith [show (875099 : ℝ) / 100000 ≤ ((29583 : ℝ) / 10000) ^ 2 by norm_num]

/-- Unified Cohn–Elkies upper-triangular Hermite constant theorem for ALL `2 ≤ d ≤ 64`. -/
theorem ce_upperTriangular_64 {d : Nat} (hd2 : 2 ≤ d) (hd64 : d ≤ 64)
    (R : _root_.Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i) :
    ∃ v : Fin d → ℤ, v ≠ 0 ∧
      ∑ i : Fin d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        (gammaBarRatCE64 d : ℝ) * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) := by
  by_cases h49 : d ≤ 49
  · have h := ce_upperTriangular (by omega) h49 R hupper hdiag
    have heq : (gammaBarRatCE64 d : ℝ) = (gammaBarRatCE d : ℝ) := by
      unfold gammaBarRatCE64 gammaBarRatCE gammaBarCE64Num
      simp [h49]
    rw [heq]; exact h
  · have hge50 : 50 ≤ d := by omega
    interval_cases d
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_50 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_51 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_52 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_53 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_54 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_55 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_56 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_57 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_58 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_59 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_60 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_61 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_62 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_63 R hupper hdiag
    · simpa [gammaBarRatCE64, gammaBarCE64Num] using ceBound_64 R hupper hdiag

/-! ## Section 3: Exact `2^24`-Scaled Constants & Harder–Narasimhan DP Theorem -/

def ln2Nat : Nat := 11629080
def deltaNat : Nat := 5051706

theorem ln2Nat_spec : Real.log 2 ≤ (ln2Nat : ℝ) / 16777216 := by
  have hx : (0 : Rat) ≤ (ln2Nat : Rat) / 16777216 := by unfold ln2Nat; positivity
  have h1 := expLowerRat_le_exp hx 12
  have h2 : (2 : Rat) ≤ expLowerRat 12 ((ln2Nat : Rat) / 16777216) := by
    unfold ln2Nat expLowerRat
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2R : (2 : ℝ) ≤ (expLowerRat 12 ((ln2Nat : Rat) / 16777216) : ℝ) := by exact_mod_cast h2
  have hexp : (2 : ℝ) ≤ Real.exp ((ln2Nat : ℝ) / 16777216) := by
    have h1' : (expLowerRat 12 ((ln2Nat : Rat) / 16777216) : ℝ) ≤
        Real.exp ((ln2Nat : ℝ) / 16777216) := by
      simpa [Rat.cast_div, Rat.cast_natCast] using h1
    exact h2R.trans h1'
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

theorem deltaNat_spec : Real.log (50 / 37 : ℝ) ≤ (deltaNat : ℝ) / 16777216 := by
  have hx : (0 : Rat) ≤ (deltaNat : Rat) / 16777216 := by unfold deltaNat; positivity
  have h1 := expLowerRat_le_exp hx 7
  have h2 : (50 / 37 : Rat) ≤ expLowerRat 7 ((deltaNat : Rat) / 16777216) := by
    unfold deltaNat expLowerRat
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2R : (50 / 37 : ℝ) ≤ (expLowerRat 7 ((deltaNat : Rat) / 16777216) : ℝ) := by
    have hc := (Rat.cast_le (K := ℝ)).mpr h2
    simpa [Rat.cast_div, Rat.cast_natCast] using hc
  have hexp : (50 / 37 : ℝ) ≤ Real.exp ((deltaNat : ℝ) / 16777216) := by
    have h1' : (expLowerRat 7 ((deltaNat : Rat) / 16777216) : ℝ) ≤
        Real.exp ((deltaNat : ℝ) / 16777216) := by
      simpa [Rat.cast_div, Rat.cast_natCast] using h1
    exact h2R.trans h1'
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp

/-- Right-boundary-shifted Gauss–Seidel vector recurrence for `gFixed(b, m) = ln d_m(b) - (m/r) ln d_r(b_final)`
when `d_r` dropped by `< 2×` during the `T`-tour `BKZ-β` pass on `[0, r)`. -/
def gsInitHN (r c0Nat : Nat) : List Nat :=
  (List.range (r + 1)).map (fun m => c0Nat * (m * (r - m)) + (m * ln2Nat + r - 1) / r)

def gsTourValHN (r β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    if m + 1 < r then
      let stop := min (m + β) r
      let s := stop - m
      lnGbNat s + ((s - 1) * gsTourValHN r β lnGbNat u m + u.getD stop 0 + (s - 1)) / s
    else
      ln2Nat

def gsTourListHN (r β : Nat) (lnGbNat : Nat → Nat) (u : List Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
    | 0, _, acc => acc.reverse
    | m + 1, prev, acc =>
      let idx := r - m
      let cur :=
        if idx < r then
          let j := idx - 1
          let stop := min (j + β) r
          let s := stop - j
          lnGbNat s + ((s - 1) * prev + u.getD stop 0 + (s - 1)) / s
        else
          ln2Nat
      go m cur (cur :: acc)
  go r 0 [0]

def gsIterHN (r β c0Nat : Nat) (lnGbNat : Nat → Nat) : Nat → List Nat
  | 0 => gsInitHN r c0Nat
  | t + 1 => gsTourListHN r β lnGbNat (gsIterHN r β c0Nat lnGbNat t)

/-- Backward DP upper bound (in `2^24`-scaled `Nat`) for `∑_{i=pos}^{r-1} max (y 0 - y i) 0`
starting from any `pos ≤ r` with `y pos ≥ y 0`. -/
def hnDpAt (r : Nat) (u : List Nat) : Nat → Nat
  | pos =>
    if h : pos < r then
      let skip := hnDpAt r u (pos + 1)
      let runs := (List.range (r - 1 - pos)).map (fun k =>
        let L := k + 1
        let c1 := L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat
        let c2 := deltaNat * (L * (L + 1) / 2)
        min c1 c2 + hnDpAt r u (pos + 1 + L))
      runs.foldl max skip
    else
      0
termination_by pos => r - pos

/-- Fast bottom-up list evaluator for `hnDpAt r u 0`, identical to `hnDpAt r u 0`. -/
def hnDpVec (r : Nat) (u : List Nat) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | 0, dp => dp
    | m + 1, dp =>
      -- `dp` currently stores `[dp(m+1), dp(m+2), ..., dp(r)]`
      let pos := m
      let skip := dp.getD 0 0
      let runs := (List.range (r - 1 - pos)).map (fun k =>
        let L := k + 1
        let c1 := L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat
        let c2 := deltaNat * (L * (L + 1) / 2)
        min c1 c2 + dp.getD L 0)
      let best := runs.foldl max skip
      go m (best :: dp)
  go r [0]

private lemma foldl_max_ge_init (l : List Nat) (init : Nat) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih =>
    exact le_trans (Nat.le_max_left init a) (ih (max init a))

private lemma foldl_max_ge_mem {l : List Nat} {x : Nat} (hx : x ∈ l) (init : Nat) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (Nat.le_max_right init x) (foldl_max_ge_init t (max init x))
    · exact ih ht (max init a)

private lemma hnDpVec_go_getD (r : Nat) (u : List Nat) :
    ∀ m (hm : m ≤ r) (dp : List Nat),
      (∀ j, j ≤ r - m → dp.getD j 0 = hnDpAt r u (m + j)) →
      ∀ pos, pos ≤ r → (hnDpVec.go r u m dp).getD pos 0 = hnDpAt r u pos
  | 0, _, dp, hdp, pos, hpos => by
      simpa [hnDpVec.go, Nat.zero_add] using hdp pos (by omega)
  | m + 1, hm, dp, hdp, pos, hpos => by
      unfold hnDpVec.go
      apply hnDpVec_go_getD r u m (by omega) _ ?_ pos hpos
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        change (List.map _ _).foldl max (dp.getD 0 0) = hnDpAt r u m
        conv_rhs => rw [hnDpAt]
        have hmr : m < r := by omega
        simp only [hmr, ↓reduceDIte]
        have hskip : dp.getD 0 0 = hnDpAt r u (m + 1) := by simpa using hdp 0 (by omega)
        rw [hskip]
        congr 1
        refine List.map_congr_left fun k hk => ?_
        have hklt : k < r - 1 - m := List.mem_range.mp hk
        have hL : dp.getD (k + 1) 0 = hnDpAt r u (m + 1 + (k + 1)) := hdp (k + 1) (by omega)
        rw [hL]
      | succ j' =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        have h' := hdp j' (by omega)
        rw [List.getD_eq_getElem?_getD] at h'
        rw [h']
        congr 1; omega

theorem hnDpVec_getD_zero (r : Nat) (u : List Nat) :
    (hnDpVec r u).getD 0 0 = hnDpAt r u 0 := by
  unfold hnDpVec
  exact hnDpVec_go_getD r u r le_rfl [0]
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simp [hnDpAt])
    0 (Nat.zero_le r)

private lemma lll_run_sum_le {y : Nat → ℝ} {y0 Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i, y (i + 1) ≥ y i - Δ)
    {a : Nat} (ha : y0 ≤ y a) :
    ∀ L : Nat,
      (∑ t ∈ Finset.range L, (y0 - y (a + 1 + t))) ≤ Δ * ((L * (L + 1) / 2 : Nat) : ℝ)
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ]
      have ih := lll_run_sum_le hΔ hstep ha L
      have hy_ge : ∀ m : Nat, y (a + m) ≥ y a - (m : ℝ) * Δ := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hs := hstep (a + m)
          have hcast : ((m + 1 : Nat) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [Nat.add_succ, hcast]
          linarith
      have hlast : y0 - y (a + 1 + L) ≤ ((L + 1 : Nat) : ℝ) * Δ := by
        have h1 := hy_ge (L + 1)
        have heq : a + 1 + L = a + (L + 1) := by omega
        rw [heq]; linarith
      have htri : (L + 1) * (L + 1 + 1) / 2 = L * (L + 1) / 2 + (L + 1) := by
        have hmul : (L + 1) * (L + 1 + 1) = L * (L + 1) + 2 * (L + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      rw [htri, Nat.cast_add]
      linarith

private lemma telescope_run_sum {g : Nat → ℝ} (y0 : ℝ) (a : Nat) :
    ∀ L : Nat,
      (∑ t ∈ Finset.range L, (y0 - (g (a + 1 + t + 1) - g (a + 1 + t)))) =
        (L : ℝ) * y0 + g (a + 1) - g (a + 1 + L)
  | 0 => by simp
  | L + 1 => by
      rw [Finset.sum_range_succ, telescope_run_sum y0 a L]
      have heq : a + 1 + (L + 1) = a + 1 + L + 1 := by omega
      rw [heq, Nat.cast_add, Nat.cast_one]
      ring

/-- **Main Harder–Narasimhan + Finite-Tour BKZ Exact DP Bound**:
For any `r ≥ 1`, sequence `g : Nat → ℝ` with `g 0 = 0`, `∀ m ≤ r, -2 * ln 2 ≤ g m ≤ u[m] / 2^24`,
and `δ = 99/100`-LLL second-difference bound `y(i+1) ≥ y(i) - ln(50/37)` (where `y i = g(i+1) - g(i)`),
the total positive defect satisfies `∑_{i=0}^{r-1} max (y 0 - y i) 0 ≤ (hnDpAt r u 0 : ℝ) / 16777216`. -/
theorem hnBkzSumPos_le {r : Nat} (hr : 1 ≤ r) (u : List Nat) (g : Nat → ℝ)
    (hg0 : g 0 = 0)
    (hg_lo : ∀ m, m ≤ r → -(2 * Real.log 2) ≤ g m)
    (hg_hi : ∀ m, m ≤ r → g m ≤ (u.getD m 0 : ℝ) / 16777216)
    (hlll : ∀ i, i + 1 < r →
      (g (i + 2) - g (i + 1)) ≥ (g (i + 1) - g i) - Real.log (50 / 37 : ℝ)) :
    (∑ i ∈ Finset.range r, max ((g 1 - g 0) - (g (i + 1) - g i)) 0) ≤
      (hnDpAt r u 0 : ℝ) / 16777216 := by
  let y : Nat → ℝ := fun i => g (i + 1) - g i
  let y0 : ℝ := y 0
  have hmain : ∀ d : Nat, ∀ pos : Nat, pos + d = r → pos < r → y0 ≤ y pos →
      (∑ i ∈ Finset.Ico pos r, max (y0 - y i) 0) ≤ (hnDpAt r u pos : ℝ) / 16777216 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro pos hpd hpos hypos
      have hsplit : Finset.Ico pos r = insert pos (Finset.Ico (pos + 1) r) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), max_eq_right (by linarith : y0 - y pos ≤ 0), zero_add]
      by_cases hlast : pos + 1 = r
      · rw [hlast, Finset.Ico_self, Finset.sum_empty]
        positivity
      · have hpos1 : pos + 1 < r := by omega
        by_cases hnext : y0 ≤ y (pos + 1)
        · have hrec := ih (d - 1) (by omega) (pos + 1) (by omega) hpos1 hnext
          have hskip_le : hnDpAt r u (pos + 1) ≤ hnDpAt r u pos := by
            conv_rhs => rw [hnDpAt]
            simp only [hpos, ↓reduceDIte]
            exact foldl_max_ge_init _ _
          have hskipR : (hnDpAt r u (pos + 1) : ℝ) / 16777216 ≤ (hnDpAt r u pos : ℝ) / 16777216 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hskip_le) (by norm_num)
          exact hrec.trans hskipR
        · -- `y (pos + 1) < y0`: take the first `q ∈ (pos + 1, r]` with `q = r ∨ y0 ≤ y q`
          push Not at hnext
          let P : Nat → Prop := fun q => pos + 1 < q ∧ (q = r ∨ y0 ≤ y q)
          have hex : ∃ q, P q := ⟨r, by omega, Or.inl rfl⟩
          classical
          let q := Nat.find hex
          have hq_spec : P q := Nat.find_spec hex
          have hq_gt : pos + 1 < q := hq_spec.1
          have hq_le : q ≤ r := Nat.find_min' hex ⟨by omega, Or.inl rfl⟩
          let L := q - (pos + 1)
          have hL_pos : 1 ≤ L := by omega
          have hL_lt : L - 1 < r - 1 - pos := by omega
          have hq_eq : pos + 1 + L = q := by omega
          have hrun_lt : ∀ i, pos + 1 ≤ i → i < q → y i < y0 := by
            intro i hi1 hiq
            rcases Nat.eq_or_lt_of_le hi1 with rfl | hgt
            · exact hnext
            · by_contra hge; push Not at hge
              exact Nat.find_min hex hiq ⟨hgt, Or.inr hge⟩
          -- Split `Ico (pos + 1) r` into `Ico (pos + 1) q` and `Ico q r`
          have hIco_split : Finset.Ico (pos + 1) r = Finset.Ico (pos + 1) q ∪ Finset.Ico q r := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hIco_disj : Disjoint (Finset.Ico (pos + 1) q) (Finset.Ico q r) := by
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_Ico] at h1 h2; omega
          rw [hIco_split, Finset.sum_union hIco_disj]
          -- Rewrite the run sum over `Finset.range L`
          have hrun_eq : (∑ i ∈ Finset.Ico (pos + 1) q, max (y0 - y i) 0) =
              ∑ t ∈ Finset.range L, (y0 - y (pos + 1 + t)) := by
            have h1 : (∑ i ∈ Finset.Ico (pos + 1) q, max (y0 - y i) 0) =
                ∑ i ∈ Finset.Ico (pos + 1) q, (y0 - y i) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [Finset.mem_Ico] at hi
              exact max_eq_left (by linarith [hrun_lt i hi.1 hi.2])
            rw [h1, Finset.sum_Ico_eq_sum_range]
          -- Bound 1: telescoping `g` bound
          have hc1 : (∑ t ∈ Finset.range L, (y0 - y (pos + 1 + t))) ≤
              ((L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat : Nat) : ℝ) / 16777216 := by
            have htel := telescope_run_sum (g := g) y0 pos L
            have hy0_le : y0 ≤ (u.getD 1 0 : ℝ) / 16777216 := by
              dsimp only [y0, y]; rw [hg0, sub_zero]; exact hg_hi 1 hr
            have hgp1 : g (pos + 1) ≤ (u.getD (pos + 1) 0 : ℝ) / 16777216 := hg_hi (pos + 1) (by omega)
            have hgq : -(2 * Real.log 2) ≤ g q := hg_lo q hq_le
            have hln2 := ln2Nat_spec
            rw [hq_eq] at htel
            have hLy0 : (L : ℝ) * y0 ≤ (L : ℝ) * ((u.getD 1 0 : ℝ) / 16777216) :=
              mul_le_mul_of_nonneg_left hy0_le (Nat.cast_nonneg L)
            have hsum_eq : (∑ t ∈ Finset.range L, (y0 - y (pos + 1 + t))) =
                (L : ℝ) * y0 + g (pos + 1) - g q := htel
            rw [hsum_eq]
            push_cast
            linarith
          -- Bound 2: LLL triangular bound
          have hc2 : (∑ t ∈ Finset.range L, (y0 - y (pos + 1 + t))) ≤
              ((deltaNat * (L * (L + 1) / 2) : Nat) : ℝ) / 16777216 := by
            -- Extend `y` beyond `r - 1` cleanly using a local function `y'` satisfying `hstep` everywhere
            let y' : Nat → ℝ := fun i => if i < r then y i else y (r - 1)
            have hy'_eq : ∀ i, i < r → y' i = y i := fun i hi => by simp [y', hi]
            have hstep' : ∀ i, y' (i + 1) ≥ y' i - Real.log (50 / 37 : ℝ) := by
              intro i
              have hΔnn : (0 : ℝ) ≤ Real.log (50 / 37 : ℝ) := Real.log_nonneg (by norm_num)
              by_cases h1 : i + 1 < r
              · rw [hy'_eq (i + 1) h1, hy'_eq i (by omega)]
                exact hlll i h1
              · by_cases h2 : i < r
                · have hir : i = r - 1 := by omega
                  simp only [y', h1, h2, ↓reduceIte]; rw [hir]; linarith
                · simp only [y', h1, h2, ↓reduceIte]; linarith
            have hlll_sum := lll_run_sum_le (y := y') (y0 := y0) (Δ := Real.log (50 / 37 : ℝ))
              (Real.log_nonneg (by norm_num)) hstep' (by rw [hy'_eq pos hpos]; exact hypos) L
            have hcongr : (∑ t ∈ Finset.range L, (y0 - y (pos + 1 + t))) =
                ∑ t ∈ Finset.range L, (y0 - y' (pos + 1 + t)) := by
              refine Finset.sum_congr rfl fun t ht => ?_
              have htL : t < L := Finset.mem_range.mp ht
              rw [hy'_eq (pos + 1 + t) (by omega)]
            rw [hcongr]
            have hmul := mul_le_mul_of_nonneg_right deltaNat_spec
              (Nat.cast_nonneg (L * (L + 1) / 2))
            calc (∑ t ∈ Finset.range L, (y0 - y' (pos + 1 + t)))
                ≤ Real.log (50 / 37 : ℝ) * ((L * (L + 1) / 2 : Nat) : ℝ) := hlll_sum
              _ ≤ ((deltaNat : ℝ) / 16777216) * ((L * (L + 1) / 2 : Nat) : ℝ) := hmul
              _ = ((deltaNat * (L * (L + 1) / 2) : Nat) : ℝ) / 16777216 := by push_cast; ring
          have hrun_min : (∑ i ∈ Finset.Ico (pos + 1) q, max (y0 - y i) 0) ≤
              ((min (L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat)
                    (deltaNat * (L * (L + 1) / 2)) : Nat) : ℝ) / 16777216 := by
            rw [hrun_eq]
            by_cases hle : L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat ≤ deltaNat * (L * (L + 1) / 2)
            · rw [Nat.min_eq_left hle]; exact hc1
            · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hc2
          -- Tail sum over `Ico q r`
          have htail : (∑ i ∈ Finset.Ico q r, max (y0 - y i) 0) ≤
              (hnDpAt r u q : ℝ) / 16777216 := by
            rcases hq_spec.2 with hqr | hyq
            · rw [hqr]; simp [Finset.Ico_self, hnDpAt]
            · by_cases hqr : q = r
              · rw [hqr]; simp [Finset.Ico_self, hnDpAt]
              · exact ih (r - q) (by omega) q (by omega) (by omega) hyq
          -- Compare against `hnDpAt r u pos`
          have hcand_le :
              min (L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat)
                  (deltaNat * (L * (L + 1) / 2)) + hnDpAt r u (pos + 1 + L) ≤
                hnDpAt r u pos := by
            conv_rhs => rw [hnDpAt]
            simp only [hpos, ↓reduceDIte]
            apply foldl_max_ge_mem
            rw [List.mem_map]
            refine ⟨L - 1, List.mem_range.mpr hL_lt, ?_⟩
            have hL1 : L - 1 + 1 = L := by omega
            simp only [hL1]
          rw [hq_eq] at hcand_le
          have hcandR :
              ((min (L * u.getD 1 0 + u.getD (pos + 1) 0 + 2 * ln2Nat)
                    (deltaNat * (L * (L + 1) / 2)) + hnDpAt r u q : Nat) : ℝ) / 16777216 ≤
              (hnDpAt r u pos : ℝ) / 16777216 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcand_le) (by norm_num)
          rw [Nat.cast_add, add_div] at hcandR
          linarith
  have h0 := hmain r 0 (Nat.zero_add r) hr le_rfl
  simpa only [Nat.Ico_zero_eq_range] using h0

/-! ## Section 4: Certified `BKZ-40 (T = 6)` Harder–Narasimhan DP Table (`r = 2..64`) -/

private def hnDpCheck40 (r : Nat) : Bool :=
  if 2 ≤ r then
    decide ((hnDpVec r (gsIterHN r 40 2525888 lnGbCENat 6)).getD 0 0 ≤ 4070863223)
  else true

theorem hnDpCheck40_all : (List.range 65).all hnDpCheck40 = true := by decide

theorem hnDpAt_b40_t6_le {r : Nat} (hr2 : 2 ≤ r) (hr64 : r ≤ 64) :
    hnDpAt r (gsIterHN r 40 2525888 lnGbCENat 6) 0 ≤ 4070863223 := by
  have h := List.all_eq_true.mp hnDpCheck40_all r (List.mem_range.mpr (by omega))
  unfold hnDpCheck40 at h
  simp only [hr2, ↓reduceIte] at h
  rw [← hnDpVec_getD_zero]
  exact of_decide_eq_true h

#print axioms theta3_scale_le
#print axioms ce_upperTriangular_64
#print axioms hnBkzSumPos_le
#print axioms hnDpAt_b40_t6_le

end HermiteSVP.Bkz.SvpBound
