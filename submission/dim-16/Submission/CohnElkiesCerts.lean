import Submission.CohnElkies
import Submission.ExpSumEnclosure

/-!
# Certified Pure-Gaussian Cohn–Elkies Bounds

Constructs complete `GaussianHermiteCert` instances and `exists_short_vector` theorems
via pure `Int`/`Nat` kernel reduction (`decide +kernel`, batched in 15-subinterval chunks
via `cover_chain` so Lean's `m_whnf_cache` stays small and fast, zero `ℚ` division inside
`decide`, zero `native_decide` / `Lean.ofReduceBool`).

### Attribution
- Mathematical method: Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*,
  Annals of Mathematics **157** (2003), 689–714.
- 1D Gaussian Poisson summation engine: David Loeffler (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`).
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

/-! ## Pure-`Int` Kernel-Decidable Bridge to `GaussianHermiteCert` -/

/-- Pure integer power `x ^ n` avoiding typeclass indirection inside `by decide`. -/
def intPow (x : Int) : ℕ → Int
  | 0 => 1
  | n + 1 => x * intPow x n

theorem intPow_eq (x : Int) : ∀ n : ℕ, intPow x n = x ^ n
  | 0 => by simp [intPow]
  | n + 1 => by
      simp only [intPow, intPow_eq x n, pow_succ']

/-- Convert pure-`Int` `((qNum, qDen), cInt)` terms into `List (ℚ × ℚ)`. -/
def termsOfInt (raw : List (Frac × Int)) : List (ℚ × ℚ) :=
  raw.map fun p => ((p.1.1 : ℚ) / (p.1.2 : ℚ), (p.2 : ℚ))

def checkTermsPosInt (raw : List (Frac × Int)) : Bool :=
  raw.all fun p => decide (0 < p.1.1) && decide (0 < p.1.2)

theorem termsOfInt_hq_pos {raw : List (Frac × Int)} (h : checkTermsPosInt raw = true) :
    ∀ p ∈ termsOfInt raw, (0 : ℚ) < p.1 := by
  unfold checkTermsPosInt at h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro p hp
  simp only [termsOfInt, List.mem_map] at hp
  rcases hp with ⟨q, hq_mem, rfl⟩
  rcases h q hq_mem with ⟨h1, h2⟩
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem primalAtZero_termsOfInt :
    ∀ (raw : List (Frac × Int)),
      primalAtZero (termsOfInt raw) = (((raw.map Prod.snd).sum : Int) : ℚ)
  | [] => by simp [termsOfInt, primalAtZero]
  | x :: xs => by
      have ih := primalAtZero_termsOfInt xs
      have hL : primalAtZero (termsOfInt (x :: xs)) = (x.2 : ℚ) + primalAtZero (termsOfInt xs) := by
        simp [termsOfInt, primalAtZero]
      rw [hL, ih]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]

theorem evalFactoredExpSumInt_zero :
    ∀ (fs : List (Frac × Int)),
      evalFactoredExpSumInt fs 0 = (((fs.map Prod.snd).sum : Int) : ℝ)
  | [] => by simp [evalFactoredExpSumInt]
  | x :: xs => by
      have ih := evalFactoredExpSumInt_zero xs
      have hL : evalFactoredExpSumInt (x :: xs) 0 = (x.2 : ℝ) + evalFactoredExpSumInt xs 0 := by
        simp [evalFactoredExpSumInt]
      rw [hL, ih]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]

def matchesPrimalInt (β0 : Frac) : List (Frac × Int) → List (Frac × Int) → Bool
  | [], [] => true
  | ((qn, qd), c) :: ts, ((dn, dd), A) :: fs =>
      decide (0 < qd) && decide (0 < dd) &&
      decide (qn * qn * dd * β0.2 = (dn * β0.2 + β0.1 * dd) * (qd * qd)) &&
      decide (c = -A) &&
      matchesPrimalInt β0 ts fs
  | _, _ => false

theorem evalPrimal_termsOfInt_eq_neg_factored (β0 : Frac) (hβ0 : 0 < β0.2) :
    ∀ (raw : List (Frac × Int)) (fs : List (Frac × Int)),
      matchesPrimalInt β0 raw fs = true →
      ∀ u : ℝ, evalPrimal (termsOfInt raw) u =
        -(Real.exp (-Real.pi * fracVal β0 * u) * evalFactoredExpSumInt fs u)
  | [], [], _, _ => by simp [termsOfInt, evalPrimal, evalFactoredExpSumInt]
  | _ :: _, [], h, _ => by simp [matchesPrimalInt] at h
  | [], _ :: _, h, _ => by simp [matchesPrimalInt] at h
  | ((qn, qd), c) :: ts, ((dn, dd), A) :: fs, h, u => by
      simp only [matchesPrimalInt, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hqd, hdd⟩, hq_eq⟩, hc_eq⟩, htl⟩
      have ih := evalPrimal_termsOfInt_eq_neg_factored β0 hβ0 ts fs htl u
      have hL : evalPrimal (termsOfInt (((qn, qd), c) :: ts)) u =
          ((c : ℚ) : ℝ) * Real.exp (-Real.pi * (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2 * u) +
            evalPrimal (termsOfInt ts) u := by
        simp [termsOfInt, evalPrimal]
      have hR : evalFactoredExpSumInt (((dn, dd), A) :: fs) u =
          (A : ℝ) * Real.exp (-Real.pi * fracVal (dn, dd) * u) +
            evalFactoredExpSumInt fs u := by
        simp [evalFactoredExpSumInt]
      rw [hL, hR, ih]
      have hqdR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hqd
      have hddR : (0 : ℝ) < (dd : ℝ) := by exact_mod_cast hdd
      have hβ0R : (0 : ℝ) < (β0.2 : ℝ) := by exact_mod_cast hβ0
      have hqR_int : (qn : ℝ) * (qn : ℝ) * (dd : ℝ) * (β0.2 : ℝ) =
          ((dn : ℝ) * (β0.2 : ℝ) + (β0.1 : ℝ) * (dd : ℝ)) * ((qd : ℝ) * (qd : ℝ)) := by
        exact_mod_cast hq_eq
      have hqR : (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2 = fracVal (dn, dd) + fracVal β0 := by
        unfold fracVal
        push_cast
        rw [div_pow, div_add_div _ _ (ne_of_gt hddR) (ne_of_gt hβ0R),
            div_eq_div_iff (ne_of_gt (pow_pos hqdR 2)) (ne_of_gt (mul_pos hddR hβ0R))]
        linear_combination hqR_int
      have hcR : ((c : ℚ) : ℝ) = -(A : ℝ) := by
        have : (c : ℝ) = -(A : ℝ) := by exact_mod_cast hc_eq
        simpa using this
      have hexp : Real.exp (-Real.pi * (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2 * u) =
          Real.exp (-Real.pi * fracVal β0 * u) * Real.exp (-Real.pi * fracVal (dn, dd) * u) := by
        rw [← Real.exp_add, hqR]; congr 1; ring
      rw [hcR, hexp]; ring

private theorem list_sum_reverse : ∀ (l : List ℝ), l.reverse.sum = l.sum
  | [] => rfl
  | x :: xs => by simp [list_sum_reverse xs, add_comm]

theorem evalDual_reverse (k : ℕ) (ts : List (ℚ × ℚ)) (v : ℝ) :
    evalDual k ts.reverse v = evalDual k ts v := by
  unfold evalDual
  rw [List.map_reverse, list_sum_reverse]

def matchesDualInt (k : ℕ) (L : Int) (β0 : Frac) :
    List (Frac × Int) → List (Frac × Int) → Bool
  | [], [] => true
  | ((qn, qd), c) :: ts, ((dn, dd), A) :: fs =>
      decide (0 < qn) && decide (0 < qd) && decide (0 < dd) &&
      decide (qd * qd * dd * β0.2 = (dn * β0.2 + β0.1 * dd) * (qn * qn)) &&
      decide (L * c * intPow qd k = A * intPow qn k) &&
      matchesDualInt k L β0 ts fs
  | _, _ => false

theorem evalDual_termsOfInt_mul_eq_factored (k : ℕ) (L : Int) (β0 : Frac) (hβ0 : 0 < β0.2) :
    ∀ (raw : List (Frac × Int)) (fs : List (Frac × Int)),
      matchesDualInt k L β0 raw fs = true →
      ∀ v : ℝ, (L : ℝ) * evalDual k (termsOfInt raw) v =
        Real.exp (-Real.pi * fracVal β0 * v) * evalFactoredExpSumInt fs v
  | [], [], _, _ => by simp [termsOfInt, evalDual, evalFactoredExpSumInt]
  | _ :: _, [], h, _ => by simp [matchesDualInt] at h
  | [], _ :: _, h, _ => by simp [matchesDualInt] at h
  | ((qn, qd), c) :: ts, ((dn, dd), A) :: fs, h, v => by
      simp only [matchesDualInt, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨⟨hqn, hqd⟩, hdd⟩, hq_eq⟩, hc_eq⟩, htl⟩
      have ih := evalDual_termsOfInt_mul_eq_factored k L β0 hβ0 ts fs htl v
      have hL : evalDual k (termsOfInt (((qn, qd), c) :: ts)) v =
          ((((c : ℚ) / ((qn : ℚ) / (qd : ℚ)) ^ k) : ℚ) : ℝ) *
            Real.exp (-Real.pi * v / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2) +
            evalDual k (termsOfInt ts) v := by
        simp [termsOfInt, evalDual]
      have hR : evalFactoredExpSumInt (((dn, dd), A) :: fs) v =
          (A : ℝ) * Real.exp (-Real.pi * fracVal (dn, dd) * v) +
            evalFactoredExpSumInt fs v := by
        simp [evalFactoredExpSumInt]
      rw [hL, hR, mul_add, ih]
      have hqnR : (0 : ℝ) < (qn : ℝ) := by exact_mod_cast hqn
      have hqdR : (0 : ℝ) < (qd : ℝ) := by exact_mod_cast hqd
      have hddR : (0 : ℝ) < (dd : ℝ) := by exact_mod_cast hdd
      have hβ0R : (0 : ℝ) < (β0.2 : ℝ) := by exact_mod_cast hβ0
      have hqR_int : (qd : ℝ) * (qd : ℝ) * (dd : ℝ) * (β0.2 : ℝ) =
          ((dn : ℝ) * (β0.2 : ℝ) + (β0.1 : ℝ) * (dd : ℝ)) * ((qn : ℝ) * (qn : ℝ)) := by
        exact_mod_cast hq_eq
      have hqR : 1 / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2 = fracVal (dn, dd) + fracVal β0 := by
        unfold fracVal
        push_cast
        rw [div_pow, one_div_div, div_add_div _ _ (ne_of_gt hddR) (ne_of_gt hβ0R),
            div_eq_div_iff (ne_of_gt (pow_pos hqnR 2)) (ne_of_gt (mul_pos hddR hβ0R))]
        linear_combination hqR_int
      rw [intPow_eq, intPow_eq] at hc_eq
      have hcR_int : (L : ℝ) * (c : ℝ) * (qd : ℝ) ^ k = (A : ℝ) * (qn : ℝ) ^ k := by
        exact_mod_cast hc_eq
      have hcR : (L : ℝ) * ((((c : ℚ) / ((qn : ℚ) / (qd : ℚ)) ^ k) : ℚ) : ℝ) = (A : ℝ) := by
        push_cast
        rw [div_pow, div_div_eq_mul_div, mul_div_assoc',
            div_eq_iff (ne_of_gt (pow_pos hqnR k))]
        linear_combination hcR_int
      have hexp : Real.exp (-Real.pi * v / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2) =
          Real.exp (-Real.pi * fracVal β0 * v) * Real.exp (-Real.pi * fracVal (dn, dd) * v) := by
        rw [← Real.exp_add]
        have hrew : -Real.pi * v / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2 =
            -Real.pi * (1 / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2) * v := by ring
        rw [hrew, hqR]; congr 1; ring
      calc (L : ℝ) * (((((c : ℚ) / ((qn : ℚ) / (qd : ℚ)) ^ k) : ℚ) : ℝ) *
              Real.exp (-Real.pi * v / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2)) +
            Real.exp (-Real.pi * fracVal β0 * v) * evalFactoredExpSumInt fs v
          = ((L : ℝ) * ((((c : ℚ) / ((qn : ℚ) / (qd : ℚ)) ^ k) : ℚ) : ℝ)) *
              Real.exp (-Real.pi * v / (((qn : ℚ) / (qd : ℚ) : ℚ) : ℝ) ^ 2) +
            Real.exp (-Real.pi * fracVal β0 * v) * evalFactoredExpSumInt fs v := by ring
        _ = Real.exp (-Real.pi * fracVal β0 * v) *
              ((A : ℝ) * Real.exp (-Real.pi * fracVal (dn, dd) * v) +
                evalFactoredExpSumInt fs v) := by
            rw [hcR, hexp]; ring

/-- Composable chaining lemma for batched `checkFactoredCoverInt` proofs + `checkFactoredTailInt`. -/
theorem cover_segment_chain {P D : ℕ} {fTerms : List (Frac × Int)} {a b : Frac}
    {cov : List (Int × Int × Int)}
    (hseg : checkFactoredCoverInt P D fTerms a b cov = true)
    (hrest : ∀ t : ℝ, fracVal b ≤ t → 0 ≤ evalFactoredExpSumInt fTerms t) :
    ∀ t : ℝ, fracVal a ≤ t → 0 ≤ evalFactoredExpSumInt fTerms t := by
  intro t ha
  by_cases hlt : t < fracVal b
  · exact checkFactoredCoverInt_sound hseg t ha hlt
  · push Not at hlt
    exact hrest t hlt

/-- Light algebraic side-condition check (instant `decide +kernel`). -/
def checkCertAlgebraInt (k a b : ℕ) (u0 β0p β0d : Frac) (L : Int)
    (raw pf df : List (Frac × Int)) : Bool :=
  let Sp : Int := (raw.map Prod.snd).sum
  let Sd : Int := (df.map Prod.snd).sum
  checkTermsPosInt raw &&
  decide (0 < b) &&
  decide (0 < u0.1) &&
  decide (0 < u0.2) &&
  decide (0 < β0p.2) &&
  decide (0 < β0d.2) &&
  decide (0 < L) &&
  decide (0 < Sp) &&
  decide (0 < Sd) &&
  decide ((intPow u0.1 k * intPow Sp 2) * (intPow (b : Int) (2 * k) * intPow L 2) <
          (intPow (a : Int) (2 * k) * intPow Sd 2) * intPow u0.2 k) &&
  matchesPrimalInt β0p raw pf &&
  matchesDualInt k L β0d raw.reverse df

def mkGaussianHermiteCertBatched {k a b : ℕ} {u0 β0p β0d : Frac} {L : Int}
    {raw pf df : List (Frac × Int)}
    (halg : checkCertAlgebraInt k a b u0 β0p β0d L raw pf df = true)
    (hvp : ∀ t : ℝ, fracVal u0 ≤ t → 0 ≤ evalFactoredExpSumInt pf t)
    (hvd : ∀ t : ℝ, fracVal (0, 1) ≤ t → 0 ≤ evalFactoredExpSumInt df t) :
    GaussianHermiteCert k a b := by
  unfold checkCertAlgebraInt at halg
  dsimp only at halg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at halg
  rcases halg with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hb_pos⟩, hu0n⟩, hu0d⟩, hβ0p⟩, hβ0d⟩, hL⟩, hSp_pos⟩, hSd_pos⟩,
    hrat⟩, hmp⟩, hmd⟩
  let Sp : Int := (raw.map Prod.snd).sum
  let Sd : Int := (df.map Prod.snd).sum
  have hSp_eq : primalAtZero (termsOfInt raw) = (Sp : ℚ) := primalAtZero_termsOfInt raw
  have hdual_at_0 : (L : ℝ) * (dualAtZero k (termsOfInt raw) : ℝ) = (Sd : ℝ) := by
    have h0 := evalDual_termsOfInt_mul_eq_factored k L β0d hβ0d raw.reverse df hmd 0
    have hrev : termsOfInt raw.reverse = (termsOfInt raw).reverse := by
      simp [termsOfInt, List.map_reverse]
    rw [hrev, evalDual_reverse, evalDual_zero, evalFactoredExpSumInt_zero] at h0
    rw [mul_zero, Real.exp_zero, one_mul] at h0
    exact h0
  have hSd_rat : (L : ℚ) * dualAtZero k (termsOfInt raw) = (Sd : ℚ) := by
    have hR : (((L : ℚ) * dualAtZero k (termsOfInt raw) : ℚ) : ℝ) = ((Sd : ℚ) : ℝ) := by
      push_cast; exact hdual_at_0
    exact_mod_cast hR
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  have hSdQ : (0 : ℚ) < (Sd : ℚ) := by exact_mod_cast hSd_pos
  have hd0_eq : dualAtZero k (termsOfInt raw) = (Sd : ℚ) / (L : ℚ) :=
    (eq_div_iff (ne_of_gt hLQ)).mpr (by rw [mul_comm]; exact hSd_rat)
  have hratio_goal :
      ((u0.1 : ℚ) / (u0.2 : ℚ)) ^ k * (primalAtZero (termsOfInt raw)) ^ 2 <
        ((a : ℚ) / (b : ℚ)) ^ (2 * k) * (dualAtZero k (termsOfInt raw)) ^ 2 := by
    rw [hSp_eq, hd0_eq]
    have hu0dQ : (0 : ℚ) < (u0.2 : ℚ) := by exact_mod_cast hu0d
    have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos
    rw [div_pow, div_mul_eq_mul_div, div_pow, div_pow, div_mul_div_comm]
    refine (div_lt_div_iff₀ (pow_pos hu0dQ k) (mul_pos (pow_pos hbQ (2 * k)) (pow_pos hLQ 2))).mpr ?_
    simp only [intPow_eq] at hrat
    have hratQ := (Int.cast_lt (R := ℚ)).mpr hrat
    simpa only [Sp, Sd, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hratQ
  have hprimal_goal : ∀ u : ℝ, (((u0.1 : ℚ) / (u0.2 : ℚ) : ℚ) : ℝ) ≤ u →
      evalPrimal (termsOfInt raw) u ≤ 0 := by
    intro u hu
    rw [evalPrimal_termsOfInt_eq_neg_factored β0p hβ0p raw pf hmp u]
    have hu' : fracVal u0 ≤ u := by
      have : (((u0.1 : ℚ) / (u0.2 : ℚ) : ℚ) : ℝ) = fracVal u0 := by
        unfold fracVal; push_cast; rfl
      rwa [← this]
    have hnn := hvp u hu'
    have hexp_pos : 0 < Real.exp (-Real.pi * fracVal β0p * u) := Real.exp_pos _
    have hprod_nn : 0 ≤ Real.exp (-Real.pi * fracVal β0p * u) * evalFactoredExpSumInt pf u :=
      mul_nonneg hexp_pos.le hnn
    linarith
  have hdual_goal : ∀ v : ℝ, 0 ≤ v → 0 ≤ evalDual k (termsOfInt raw) v := by
    intro v hv
    have hv' : fracVal (0, 1) ≤ v := by
      have : fracVal (0, 1) = 0 := by unfold fracVal; simp
      rwa [this]
    have hnn := hvd v hv'
    have hmul := evalDual_termsOfInt_mul_eq_factored k L β0d hβ0d raw.reverse df hmd v
    have hrev : termsOfInt raw.reverse = (termsOfInt raw).reverse := by
      simp [termsOfInt, List.map_reverse]
    rw [hrev, evalDual_reverse] at hmul
    have hexp_pos : 0 < Real.exp (-Real.pi * fracVal β0d * v) := Real.exp_pos _
    have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hrhs_nn : 0 ≤ (L : ℝ) * evalDual k (termsOfInt raw) v := by
      rw [hmul]; exact mul_nonneg hexp_pos.le hnn
    exact nonneg_of_mul_nonneg_right hrhs_nn hLR
  exact {
    u0 := (u0.1 : ℚ) / (u0.2 : ℚ)
    terms := termsOfInt raw
    hq_pos := termsOfInt_hq_pos hq
    hu0_pos := div_pos (by exact_mod_cast hu0n) (by exact_mod_cast hu0d)
    hf0_pos := by rw [hSp_eq]; exact_mod_cast hSp_pos
    hfh0_pos := by rw [hd0_eq]; exact div_pos hSdQ hLQ
    hprimal_nonpos := hprimal_goal
    hdual_nonneg := hdual_goal
    hratio_lt := hratio_goal
  }

/-! ## Certificate `dim16_1761_1000` (`k = 16`, `γ = 1761 / 1000`) -/

def rawTerms_dim16_1761_1000 : List (Frac × Int) := [
    (((13492928512 : Int), (17249876309 : Int)), (-1141406814464702973886 : Int)),
    (((481890304 : Int), (594823321 : Int)), (21340148453721564466430 : Int)),
    (((17210368 : Int), (20511149 : Int)), (-186591107245089458237784 : Int)),
    (((614656 : Int), (707281 : Int)), (1006800482455703678069426 : Int)),
    (((21952 : Int), (24389 : Int)), (-3727356818319557795595238 : Int)),
    (((784 : Int), (841 : Int)), (9963893237417877471229893 : Int)),
    (((28 : Int), (29 : Int)), (-19722666118848430101584636 : Int)),
    (((1 : Int), (1 : Int)), (29192687966098714449346795 : Int)),
    (((29 : Int), (28 : Int)), (-32261000821093543603535029 : Int)),
    (((841 : Int), (784 : Int)), (26283529111473303992293626 : Int)),
    (((24389 : Int), (21952 : Int)), (-15360455660469633841882068 : Int)),
    (((707281 : Int), (614656 : Int)), (6109865338430890642699549 : Int)),
    (((20511149 : Int), (17210368 : Int)), (-1486389938201533956224834 : Int)),
    (((594823321 : Int), (481890304 : Int)), (167518638692945395667639 : Int))]
def primalFactoredInt_dim16_1761_1000 : List (Frac × Int) := [
    (((0 : Int), (1 : Int)), (1141406814464702973886 : Int)),
    (((13236441110085107712 : Int), (297558232675799463481 : Int)), (-21340148453721564466430 : Int)),
    (((27435225515163648000 : Int), (297558232675799463481 : Int)), (186591107245089458237784 : Int)),
    (((42666319500713459712 : Int), (297558232675799463481 : Int)), (-1006800482455703678069426 : Int)),
    (((59004776186743296000 : Int), (297558232675799463481 : Int)), (3727356818319557795595238 : Int)),
    (((76531105361425811712 : Int), (297558232675799463481 : Int)), (-9963893237417877471229893 : Int)),
    (((95331670203145194000 : Int), (297558232675799463481 : Int)), (19722666118848430101584636 : Int)),
    (((115499112845856929337 : Int), (297558232675799463481 : Int)), (-29192687966098714449346795 : Int)),
    (((107512123733672402018625 : Int), (233285654417826779369104 : Int)), (32261000821093543603535029 : Int)),
    (((98553554006978962063490697 : Int), (182895953063576195025377536 : Int)), (-26283529111473303992293626 : Int)),
    (((89262051550286317116604100625 : Int), (143390427201843736899895988224 : Int)), (15360455660469633841882068 : Int)),
    (((80070139256037728551691453392857 : Int), (112418094926245489729518454767616 : Int)), (-6109865338430890642699549 : Int)),
    (((71259578173689327423568397640902625 : Int), (88135786422176463947942468537810944 : Int)), (1486389938201533956224834 : Int)),
    (((63003048634612216969112196520606859817 : Int), (69098456554986347735186895333643780096 : Int)), (-167518638692945395667639 : Int))]
def dualFactoredInt_dim16_1761_1000 : List (Frac × Int) := [
    (((0 : Int), (1 : Int)), (854877050936248502071220477362330008819155502239271438169935376267314873024629021709849958764670121388762346524709008002835291107564561727499174005333332588455838353097410748733745752348596005275171858266683296831941382164438603556640965767311791462058350797762623213491931214843342064801995611721309592898941893176408932352 : Int)),
    (((16883215701639168 : Int), (353814783205469041 : Int)), (-13298808895175296165691140438283159157071499244139592772714391004405680344071108774903371638149364147512515375030653294963241232622915336925577380526186408268563898296726949098289638323816354646262128172813944791832152629617103747787562332919504963731864417331822488910664002625494205748064559098668241382897516304391693402112 : Int)),
    (((34993910095872000 : Int), (353814783205469041 : Int)), (95840946009319430267661578274612397443337981764577988288137986778780339827699852236625626494569570393438133582526644587296895556767245783630188603158232024168681005085937531330994346163757614864664648402922538896258787275998125664342682529813135554354284082887513829861818693812461722202422203575304261406790800571724812255232 : Int)),
    (((54421325893767168 : Int), (353814783205469041 : Int)), (-422438038364761072639301058333066782665801642159171504197407625184624729254954447823789129116214416809915051585580823649088071817117965429640270162611569462265576707812575575188445885090341130238978539976011827442163397618092154350786664542641652519498029278667664475353034572863534663775915241025200918374207371206093044711424 : Int)),
    (((75261194115744000 : Int), (353814783205469041 : Int)), (1267307663349958981398420659556214041708722475128403152851028309107350292429315887463595308371456826876174015590950232066989467844840747915342205823929983346467359362842319723145745614289281154753368876138913803879199454582911890195582953359260743662550919228649866733981999309910379965143062877487915922045424081851913934471168 : Int)),
    (((97616205818145168 : Int), (353814783205469041 : Int)), (-2727191811744304755066257931233486714704866731083499776904442967492692347129968380774921636311450651841099743772712169022652674808436118267109418581631318247238695127996332252885287022651333439642033855588729450631453237773416312854067358348246551416769377346247749604600104046550605308796974874515085797318320507548148927823872 : Int)),
    (((121596518116256625 : Int), (353814783205469041 : Int)), (4326646347635047826324831937942711727411891748963923421064281993616866045823670670149102205606360480394257414883480940307316618328349934382194064177896882291229744876769955198198442430262850403673335026883673704195302996199270163473723688847632314209975858595600698299220904426696725697063739464213883400842628364631471093186560 : Int)),
    (((115499112845856929337 : Int), (277390790033087728144 : Int)), (-5124864657122436938597400880602666252401240158482091754370078422220892881465304396207411920449921702384853739797333633379028290143876848896614546199786985357979320303045593218834897404674921824075058768560825273697255759188232491290517525731127829803690719935847241232631071511705463429509637646386483917580219302387857487822848 : Int)),
    (((107512123733672402018625 : Int), (217474379385940778864896 : Int)), (4539262604931395197613597421067007678732367565208480189899504236744417649513246915160962227377215242822358051157358670404844772882419012791425077053442537266099320763133030414303032651114887381351081678338059007474845729506632873681873663932195528861714314014969257004206816333724908371886489020821707126050841311197423441281024 : Int)),
    (((98553554006978962063490697 : Int), (170499913438577570630078464 : Int)), (-2977122309996935473274862757740867634284658741511667756151649955778832980353183071244105479068176201265675266687534756637416019172583005289493290377311200178839232506421818646852299112962175537326419773546080910844530399512633913966364802086244927094354536916145708835156973383042681833114774565120205650950837173212616520105984 : Int)),
    (((89262051550286317116604100625 : Int), (133671932135844815373981515776 : Int)), (1409868435620325643515999348351160774709290017958303898095769068808188671264105252325820180377956474444315335286670363618952292991887076502401734832933653644265306405142594148645885761710262986326606778777002053176457424591447961468309447749866749427078140185292053377967715090926652124633831804385498129354458141930033216749568 : Int)),
    (((80070139256037728551691453392857 : Int), (104798794794502335253201508368384 : Int)), (-458105577436436046348283729977007008838361390859512633263311119342814598549695815442964973812676510210460472946519486984313858378545648980981608941349878583703675876126436937357390865705064658123132455711852785932594910595321082954347048691578383898356731233339015667357271185722557764050149539241449456611587145152916159987712 : Int)),
    (((71259578173689327423568397640902625 : Int), (82162255118889830838509982560813056 : Int)), (91856847969719473748968532217808222745879528324839330878412499344804542185513005054926964499408659388264250151882058300936230532760140361486345369465821054897861356345296779934039617942048175212525211590743988974623132838351672639168673868297067887596062189171035498669475960532492045308058869390552021402179122190270846730240 : Int)),
    (((63003048634612216969112196520606859817 : Int), (64415208013209627377391826327677435904 : Int)), (-8613785015937292068974647850877450059575531859848787287544556587880980953539693915017064539558955415773698127932736419131994676792778621419629810796143371295191751683888598577668197152162429805372311476756994914573534783736666061367178487189291730619521263093924162677019952394439390922419736042629342526795006239725423160223 : Int))]

private theorem alg_ok_dim16_1761_1000 :
    checkCertAlgebraInt 16 1761 1000
      ((72 : Int), (25 : Int)) ((182059119829942534144 : Int), (297558232675799463481 : Int)) ((232218265089212416 : Int), (353814783205469041 : Int)) (148209933688174076663683640189647005993133366993466905387146713540333374961290821383942307749427692685088865705405056215180290352710182498657506942058215795136377989354585759848670744584833171067934255731649216676727311260477853515175974671074644662356040498700752608999685128627291060374695627527815168 : Int)
      rawTerms_dim16_1761_1000 primalFactoredInt_dim16_1761_1000 dualFactoredInt_dim16_1761_1000 = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_seg_0 :
    checkFactoredCoverInt 64 8 primalFactoredInt_dim16_1761_1000 ((72 : Int), (25 : Int)) ((926 : Int), (100 : Int))
      [((605 : Int), (29 : Int), (200 : Int)), ((663 : Int), (29 : Int), (200 : Int)), ((375 : Int), (29 : Int), (100 : Int)), ((837 : Int), (29 : Int), (200 : Int)), ((895 : Int), (29 : Int), (200 : Int)), ((953 : Int), (29 : Int), (200 : Int)), ((1011 : Int), (29 : Int), (200 : Int)), ((549 : Int), (29 : Int), (100 : Int)), ((607 : Int), (29 : Int), (100 : Int)), ((665 : Int), (29 : Int), (100 : Int)), ((1417 : Int), (29 : Int), (200 : Int)), ((1475 : Int), (29 : Int), (200 : Int)), ((781 : Int), (29 : Int), (100 : Int)), ((839 : Int), (29 : Int), (100 : Int)), ((897 : Int), (29 : Int), (100 : Int))] = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_seg_1 :
    checkFactoredCoverInt 64 8 primalFactoredInt_dim16_1761_1000 ((926 : Int), (100 : Int)) ((1622 : Int), (100 : Int))
      [((955 : Int), (29 : Int), (100 : Int)), ((1013 : Int), (29 : Int), (100 : Int)), ((2113 : Int), (29 : Int), (200 : Int)), ((4313 : Int), (29 : Int), (400 : Int)), ((4371 : Int), (29 : Int), (400 : Int)), ((2229 : Int), (29 : Int), (200 : Int)), ((2287 : Int), (29 : Int), (200 : Int)), ((1187 : Int), (29 : Int), (100 : Int)), ((1245 : Int), (29 : Int), (100 : Int)), ((1303 : Int), (29 : Int), (100 : Int)), ((1361 : Int), (29 : Int), (100 : Int)), ((1419 : Int), (29 : Int), (100 : Int)), ((1477 : Int), (29 : Int), (100 : Int)), ((1535 : Int), (29 : Int), (100 : Int)), ((1593 : Int), (29 : Int), (100 : Int))] = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_seg_2 :
    checkFactoredCoverInt 64 8 primalFactoredInt_dim16_1761_1000 ((1622 : Int), (100 : Int)) ((2492 : Int), (100 : Int))
      [((1651 : Int), (29 : Int), (100 : Int)), ((1709 : Int), (29 : Int), (100 : Int)), ((1767 : Int), (29 : Int), (100 : Int)), ((1825 : Int), (29 : Int), (100 : Int)), ((1883 : Int), (29 : Int), (100 : Int)), ((1941 : Int), (29 : Int), (100 : Int)), ((1999 : Int), (29 : Int), (100 : Int)), ((2057 : Int), (29 : Int), (100 : Int)), ((2115 : Int), (29 : Int), (100 : Int)), ((2173 : Int), (29 : Int), (100 : Int)), ((2231 : Int), (29 : Int), (100 : Int)), ((2289 : Int), (29 : Int), (100 : Int)), ((2347 : Int), (29 : Int), (100 : Int)), ((2405 : Int), (29 : Int), (100 : Int)), ((2463 : Int), (29 : Int), (100 : Int))] = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_seg_3 :
    checkFactoredCoverInt 64 8 primalFactoredInt_dim16_1761_1000 ((2492 : Int), (100 : Int)) ((3362 : Int), (100 : Int))
      [((2521 : Int), (29 : Int), (100 : Int)), ((2579 : Int), (29 : Int), (100 : Int)), ((2637 : Int), (29 : Int), (100 : Int)), ((2695 : Int), (29 : Int), (100 : Int)), ((2753 : Int), (29 : Int), (100 : Int)), ((2811 : Int), (29 : Int), (100 : Int)), ((2869 : Int), (29 : Int), (100 : Int)), ((2927 : Int), (29 : Int), (100 : Int)), ((2985 : Int), (29 : Int), (100 : Int)), ((3043 : Int), (29 : Int), (100 : Int)), ((3101 : Int), (29 : Int), (100 : Int)), ((3159 : Int), (29 : Int), (100 : Int)), ((3217 : Int), (29 : Int), (100 : Int)), ((3275 : Int), (29 : Int), (100 : Int)), ((3333 : Int), (29 : Int), (100 : Int))] = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_seg_4 :
    checkFactoredCoverInt 64 8 primalFactoredInt_dim16_1761_1000 ((3362 : Int), (100 : Int)) ((40 : Int), (1 : Int))
      [((3391 : Int), (29 : Int), (100 : Int)), ((3449 : Int), (29 : Int), (100 : Int)), ((3507 : Int), (29 : Int), (100 : Int)), ((3565 : Int), (29 : Int), (100 : Int)), ((3623 : Int), (29 : Int), (100 : Int)), ((3681 : Int), (29 : Int), (100 : Int)), ((3739 : Int), (29 : Int), (100 : Int)), ((3797 : Int), (29 : Int), (100 : Int)), ((3855 : Int), (29 : Int), (100 : Int)), ((3913 : Int), (29 : Int), (100 : Int)), ((3971 : Int), (29 : Int), (100 : Int))] = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_tail :
    checkFactoredTailInt 64 primalFactoredInt_dim16_1761_1000 ((40 : Int), (1 : Int)) = true := by
  decide +kernel

private theorem primal_dim16_1761_1000_halfline :
    ∀ t : ℝ, fracVal ((72 : Int), (25 : Int)) ≤ t → 0 ≤ evalFactoredExpSumInt primalFactoredInt_dim16_1761_1000 t :=
  (cover_segment_chain primal_dim16_1761_1000_seg_0 (cover_segment_chain primal_dim16_1761_1000_seg_1 (cover_segment_chain primal_dim16_1761_1000_seg_2 (cover_segment_chain primal_dim16_1761_1000_seg_3 (cover_segment_chain primal_dim16_1761_1000_seg_4 (fun t ht => checkFactoredTailInt_sound primal_dim16_1761_1000_tail ht))))))

private theorem dual_dim16_1761_1000_seg_0 :
    checkFactoredCoverInt 64 8 dualFactoredInt_dim16_1761_1000 ((0 : Int), (1 : Int)) ((350 : Int), (64 : Int))
      [((5 : Int), (5 : Int), (16 : Int)), ((15 : Int), (5 : Int), (16 : Int)), ((25 : Int), (5 : Int), (16 : Int)), ((35 : Int), (5 : Int), (16 : Int)), ((85 : Int), (5 : Int), (32 : Int)), ((185 : Int), (5 : Int), (64 : Int)), ((195 : Int), (5 : Int), (64 : Int)), ((405 : Int), (5 : Int), (128 : Int)), ((415 : Int), (5 : Int), (128 : Int)), ((215 : Int), (5 : Int), (64 : Int)), ((115 : Int), (5 : Int), (32 : Int)), ((65 : Int), (5 : Int), (16 : Int)), ((75 : Int), (5 : Int), (16 : Int)), ((165 : Int), (5 : Int), (32 : Int)), ((345 : Int), (5 : Int), (64 : Int))] = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_seg_1 :
    checkFactoredCoverInt 64 8 dualFactoredInt_dim16_1761_1000 ((350 : Int), (64 : Int)) ((300 : Int), (32 : Int))
      [((355 : Int), (5 : Int), (64 : Int)), ((365 : Int), (5 : Int), (64 : Int)), ((375 : Int), (5 : Int), (64 : Int)), ((195 : Int), (5 : Int), (32 : Int)), ((105 : Int), (5 : Int), (16 : Int)), ((115 : Int), (5 : Int), (16 : Int)), ((125 : Int), (5 : Int), (16 : Int)), ((265 : Int), (5 : Int), (32 : Int)), ((1085 : Int), (5 : Int), (128 : Int)), ((1095 : Int), (5 : Int), (128 : Int)), ((1105 : Int), (5 : Int), (128 : Int)), ((1115 : Int), (5 : Int), (128 : Int)), ((565 : Int), (5 : Int), (64 : Int)), ((575 : Int), (5 : Int), (64 : Int)), ((295 : Int), (5 : Int), (32 : Int))] = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_seg_2 :
    checkFactoredCoverInt 64 8 dualFactoredInt_dim16_1761_1000 ((300 : Int), (32 : Int)) ((300 : Int), (16 : Int))
      [((155 : Int), (5 : Int), (16 : Int)), ((165 : Int), (5 : Int), (16 : Int)), ((175 : Int), (5 : Int), (16 : Int)), ((185 : Int), (5 : Int), (16 : Int)), ((195 : Int), (5 : Int), (16 : Int)), ((205 : Int), (5 : Int), (16 : Int)), ((215 : Int), (5 : Int), (16 : Int)), ((225 : Int), (5 : Int), (16 : Int)), ((235 : Int), (5 : Int), (16 : Int)), ((245 : Int), (5 : Int), (16 : Int)), ((255 : Int), (5 : Int), (16 : Int)), ((265 : Int), (5 : Int), (16 : Int)), ((275 : Int), (5 : Int), (16 : Int)), ((285 : Int), (5 : Int), (16 : Int)), ((295 : Int), (5 : Int), (16 : Int))] = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_seg_3 :
    checkFactoredCoverInt 64 8 dualFactoredInt_dim16_1761_1000 ((300 : Int), (16 : Int)) ((450 : Int), (16 : Int))
      [((305 : Int), (5 : Int), (16 : Int)), ((315 : Int), (5 : Int), (16 : Int)), ((325 : Int), (5 : Int), (16 : Int)), ((335 : Int), (5 : Int), (16 : Int)), ((345 : Int), (5 : Int), (16 : Int)), ((355 : Int), (5 : Int), (16 : Int)), ((365 : Int), (5 : Int), (16 : Int)), ((375 : Int), (5 : Int), (16 : Int)), ((385 : Int), (5 : Int), (16 : Int)), ((395 : Int), (5 : Int), (16 : Int)), ((405 : Int), (5 : Int), (16 : Int)), ((415 : Int), (5 : Int), (16 : Int)), ((425 : Int), (5 : Int), (16 : Int)), ((435 : Int), (5 : Int), (16 : Int)), ((445 : Int), (5 : Int), (16 : Int))] = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_seg_4 :
    checkFactoredCoverInt 64 8 dualFactoredInt_dim16_1761_1000 ((450 : Int), (16 : Int)) ((600 : Int), (16 : Int))
      [((455 : Int), (5 : Int), (16 : Int)), ((465 : Int), (5 : Int), (16 : Int)), ((475 : Int), (5 : Int), (16 : Int)), ((485 : Int), (5 : Int), (16 : Int)), ((495 : Int), (5 : Int), (16 : Int)), ((505 : Int), (5 : Int), (16 : Int)), ((515 : Int), (5 : Int), (16 : Int)), ((525 : Int), (5 : Int), (16 : Int)), ((535 : Int), (5 : Int), (16 : Int)), ((545 : Int), (5 : Int), (16 : Int)), ((555 : Int), (5 : Int), (16 : Int)), ((565 : Int), (5 : Int), (16 : Int)), ((575 : Int), (5 : Int), (16 : Int)), ((585 : Int), (5 : Int), (16 : Int)), ((595 : Int), (5 : Int), (16 : Int))] = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_seg_5 :
    checkFactoredCoverInt 64 8 dualFactoredInt_dim16_1761_1000 ((600 : Int), (16 : Int)) ((40 : Int), (1 : Int))
      [((605 : Int), (5 : Int), (16 : Int)), ((615 : Int), (5 : Int), (16 : Int)), ((625 : Int), (5 : Int), (16 : Int)), ((635 : Int), (5 : Int), (16 : Int))] = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_tail :
    checkFactoredTailInt 64 dualFactoredInt_dim16_1761_1000 ((40 : Int), (1 : Int)) = true := by
  decide +kernel

private theorem dual_dim16_1761_1000_halfline :
    ∀ t : ℝ, fracVal ((0 : Int), (1 : Int)) ≤ t → 0 ≤ evalFactoredExpSumInt dualFactoredInt_dim16_1761_1000 t :=
  (cover_segment_chain dual_dim16_1761_1000_seg_0 (cover_segment_chain dual_dim16_1761_1000_seg_1 (cover_segment_chain dual_dim16_1761_1000_seg_2 (cover_segment_chain dual_dim16_1761_1000_seg_3 (cover_segment_chain dual_dim16_1761_1000_seg_4 (cover_segment_chain dual_dim16_1761_1000_seg_5 (fun t ht => checkFactoredTailInt_sound dual_dim16_1761_1000_tail ht)))))))

def cert_dim16_1761_1000 : GaussianHermiteCert 16 1761 1000 :=
  mkGaussianHermiteCertBatched alg_ok_dim16_1761_1000 primal_dim16_1761_1000_halfline dual_dim16_1761_1000_halfline

theorem exists_short_vector_dim16_1761_1000 (B : Matrix (Fin 16) (Fin 16) ℝ) (hdet : B.det ≠ 0) :
    ∃ c : Fin 16 → ℤ, c ≠ 0 ∧
      vecSqNorm (B.mulVec fun j => (c j : ℝ)) ≤
        ((1761 : ℝ) / (1000 : ℝ)) ^ 2 * |B.det| ^ ((2 : ℝ) / (16 : ℝ)) :=
  exists_short_vector_of_cert (by decide) (by decide) (by decide) cert_dim16_1761_1000 B hdet

end HermiteSVP.CohnElkies.Certs
