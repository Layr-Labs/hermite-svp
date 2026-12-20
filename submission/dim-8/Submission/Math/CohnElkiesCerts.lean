import Mathlib.Analysis.Real.Pi.Bounds
import Submission.Math.CohnElkies

/-!
# Pure-Integer Cohn–Elkies Certificates for Dimensions `1 ≤ k ≤ 8`

Proves that every full-rank integer lattice of dimension `1 ≤ k ≤ 8` contains a nonzero
vector `v` satisfying `HermiteLengthBound 177 125 B v` (`γ = 177/125 = 1.416`, within
`0.13%` of the optimal `E_8` constant `√2 ≈ 1.414214`).

All polynomial and sum-of-squares identities are verified over pure `List ℤ` (zero
`Rat.gcd` kernel overhead) and lifted to `CohnElkies.cohn_elkies_shortest_vector`.
-/

namespace HermiteSVP.LLL.CohnElkies

open HermiteSVP

/-! ## 1. Pure-Integer Polynomial Algebra & Verification Combinator -/

def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalZ cs x

def polyTrimZ : List ℤ → List ℤ
  | [] => []
  | a :: as =>
    match polyTrimZ as with
    | [] => if a == 0 then [] else [a]
    | bs => a :: bs

def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddZ as bs

def polyScaleZ (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (s * a) :: polyScaleZ s as

def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ as q)

def polyDerivAuxZ (idx : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => ((idx : ℤ) * c) :: polyDerivAuxZ (idx + 1) cs

def polyDerivZ : List ℤ → List ℤ
  | [] => []
  | _ :: cs => polyDerivAuxZ 1 cs

def polyPowXZ : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, p => 0 :: polyPowXZ n p

def polyCompAffZ (p0 q0 : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => polyAddZ [a * q0 ^ as.length] (polyMulZ [p0, 1] (polyCompAffZ p0 q0 as))

def lagPolyHalfZ (k : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | m + 1 =>
    let prev := lagPolyHalfZ k m
    polyAddZ (polyMulZ [(k : ℤ) + 2 * (m : ℤ), -2] prev) (polyScaleZ 2 (0 :: polyDerivZ prev))

def dualPolyHalfAuxZ (k d m : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs =>
    polyAddZ (polyScaleZ (c * 2 ^ (d - m)) (lagPolyHalfZ k m)) (dualPolyHalfAuxZ k d (m + 1) cs)

def dualPolyHalfZ (k : ℕ) (p : List ℤ) : List ℤ :=
  dualPolyHalfAuxZ k (p.length - 1) 0 p

def prodSqZ : List (ℤ × ℤ) → List ℤ
  | [] => [1]
  | (a, b) :: rs => polyMulZ (polyMulZ [a, b] [a, b]) (prodSqZ rs)

def evalSOSZ (rem : List ℤ) : List (ℤ × ℕ × ℤ × ℤ) → List ℤ
  | [] => rem
  | (c, e, a0, a1) :: ts =>
    polyAddZ (polyScaleZ c (polyPowXZ e (polyMulZ [a0, a1] [a0, a1]))) (evalSOSZ rem ts)

def allNonnegZ (p : List ℤ) : Bool :=
  p.all (fun c => decide (0 ≤ c))

def verifyCertZ (k gammaNum gammaDen p0 q0 : ℕ) (Pz : List ℤ)
    (Lp : ℤ) (prs : List (ℤ × ℤ)) (SP : List ℤ)
    (Lq : ℤ) (qrs : List (ℤ × ℤ)) (rem : List ℤ) (terms : List (ℤ × ℕ × ℤ × ℤ)) : Bool :=
  let Qz := dualPolyHalfZ k Pz
  let P0 := Pz.headD 0
  let Q0 := Qz.headD 0
  let d := Pz.length - 1
  decide (0 < p0) && decide (0 < q0) && !Pz.isEmpty &&
  decide (0 < Lp) && decide (0 < Lq) &&
  decide (0 < P0) && decide (0 < Q0) &&
  allNonnegZ SP && allNonnegZ rem && terms.all (fun t => decide (0 ≤ t.1)) &&
  (polyTrimZ (polyScaleZ Lp (polyCompAffZ (p0 : ℤ) (q0 : ℤ) Pz)) ==
    polyTrimZ (polyMulZ (polyMulZ [0, -1] (prodSqZ prs)) SP)) &&
  (polyTrimZ (polyScaleZ Lq Qz) ==
    polyTrimZ (polyMulZ (prodSqZ qrs) (evalSOSZ rem terms))) &&
  decide ((p0 ^ k) * (100000000000000000000 ^ k) * (P0.toNat * 2 ^ d) ^ 2 * (gammaDen ^ (2 * k)) <
    (q0 ^ k) * (314159265358979323846 ^ k) * (Q0.toNat) ^ 2 * (gammaNum ^ (2 * k)))

lemma evalZ_eq_evalR (p : List ℤ) (x : ℝ) : evalZ p x = evalR (p.map (Int.cast : ℤ → ℚ)) x := by
  induction p with
  | nil => simp [evalZ, evalR]
  | cons a as ih => simp [evalZ, evalR, ih]

lemma evalZ_zero (p : List ℤ) : evalZ p 0 = (p.headD 0 : ℝ) := by
  cases p <;> simp [evalZ]

lemma evalZ_trim (p : List ℤ) (x : ℝ) : evalZ (polyTrimZ p) x = evalZ p x := by
  induction p with
  | nil => simp [polyTrimZ, evalZ]
  | cons a as ih =>
    simp only [polyTrimZ]
    cases h : polyTrimZ as with
    | nil =>
      rw [h] at ih
      simp only [evalZ] at ih
      by_cases ha : a == 0
      · simp only [ha, ↓reduceIte, evalZ]
        have ha0 : a = 0 := beq_iff_eq.mp ha
        rw [ha0, ← ih]; simp
      · simp only [ha, Bool.false_eq_true, ↓reduceIte, evalZ, ← ih, mul_zero, add_zero]
    | cons b bs =>
      rw [h] at ih
      change (a : ℝ) + x * evalZ (b :: bs) x = (a : ℝ) + x * evalZ as x
      rw [ih]

lemma evalZ_add (p q : List ℤ) (x : ℝ) : evalZ (polyAddZ p q) x = evalZ p x + evalZ q x := by
  induction p generalizing q with
  | nil => simp [polyAddZ, evalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ, evalZ]
    | cons b bs => simp [polyAddZ, evalZ, ih bs]; ring

lemma evalZ_scale (s : ℤ) (p : List ℤ) (x : ℝ) : evalZ (polyScaleZ s p) x = (s : ℝ) * evalZ p x := by
  induction p with
  | nil => simp [polyScaleZ, evalZ]
  | cons a as ih => simp [polyScaleZ, evalZ, ih]; ring

lemma evalZ_mul (p q : List ℤ) (x : ℝ) : evalZ (polyMulZ p q) x = evalZ p x * evalZ q x := by
  induction p with
  | nil => simp [polyMulZ, evalZ]
  | cons a as ih => simp [polyMulZ, evalZ_add, evalZ_scale, evalZ, ih]; ring

lemma evalZ_powX (n : ℕ) (p : List ℤ) (x : ℝ) : evalZ (polyPowXZ n p) x = x ^ n * evalZ p x := by
  induction n with
  | zero => simp [polyPowXZ]
  | succ n ih => simp [polyPowXZ, evalZ, ih, pow_succ]; ring

lemma evalZ_compAff (p0 q0 : ℤ) (hq0 : (q0 : ℝ) ≠ 0) : ∀ (p : List ℤ) (v : ℝ),
    p ≠ [] → evalZ (polyCompAffZ p0 q0 p) v = (q0 : ℝ) ^ (p.length - 1) * evalZ p (((p0 : ℝ) + v) / (q0 : ℝ))
  | [], _, h => absurd rfl h
  | [a], v, _ => by simp [polyCompAffZ, polyAddZ, polyMulZ, polyScaleZ, evalZ]
  | a :: b :: bs, v, _ => by
    have ih := evalZ_compAff p0 q0 hq0 (b :: bs) v (List.cons_ne_nil _ _)
    rw [polyCompAffZ, evalZ_add, evalZ_mul, ih]
    simp only [List.length_cons, Nat.add_sub_cancel, evalZ, mul_zero, add_zero]
    push_cast
    rw [pow_succ]
    field_simp [hq0]

private lemma polyDerivAuxZ_map (idx : ℕ) (p : List ℤ) :
    (polyDerivAuxZ idx p).map (Int.cast : ℤ → ℚ) = polyDerivAux idx (p.map (Int.cast : ℤ → ℚ)) := by
  induction p generalizing idx with
  | nil => rfl
  | cons c cs ih => simp [polyDerivAuxZ, polyDerivAux, ih]

private lemma hasDerivAt_evalZ (p : List ℤ) (x : ℝ) :
    HasDerivAt (fun y => evalZ p y) (evalZ (polyDerivZ p) x) x := by
  have hfn : (fun y => evalZ p y) = fun y => evalR (p.map (Int.cast : ℤ → ℚ)) y := funext (evalZ_eq_evalR p)
  rw [hfn, evalZ_eq_evalR]
  have hd : (polyDerivZ p).map (Int.cast : ℤ → ℚ) = polyDeriv (p.map (Int.cast : ℤ → ℚ)) := by
    cases p with
    | nil => rfl
    | cons _ cs => simp [polyDerivZ, polyDeriv, polyDerivAuxZ_map]
  rw [hd]
  exact hasDerivAt_evalR _ x

lemma evalZ_lagPolyHalfZ (k : ℕ) : ∀ (m : ℕ) (x : ℝ),
    evalZ (lagPolyHalfZ k m) x = (2 : ℝ) ^ m * evalR (lagPoly ((k : ℚ) / 2) m) x
  | 0, x => by simp [lagPolyHalfZ, lagPoly, evalZ, evalR]
  | m + 1, x => by
    have ih := evalZ_lagPolyHalfZ k m
    have ih_d : evalZ (polyDerivZ (lagPolyHalfZ k m)) x =
        (2 : ℝ) ^ m * evalR (polyDeriv (lagPoly ((k : ℚ) / 2) m)) x := by
      have h1 := hasDerivAt_evalZ (lagPolyHalfZ k m) x
      have h2 := (hasDerivAt_evalR (lagPoly ((k : ℚ) / 2) m) x).const_mul ((2 : ℝ) ^ m)
      have hfn : (fun y => evalZ (lagPolyHalfZ k m) y) =
          fun y => (2 : ℝ) ^ m * evalR (lagPoly ((k : ℚ) / 2) m) y := funext ih
      rw [hfn] at h1
      exact h1.unique h2
    simp only [lagPolyHalfZ, lagPoly, evalZ_add, evalZ_mul, evalZ_scale, evalZ,
      evalR_add, evalR_mul, evalR, ih x, ih_d, pow_succ]
    push_cast
    ring

private lemma evalZ_dualPolyHalfAuxZ (k d : ℕ) : ∀ (m : ℕ) (cs : List ℤ) (x : ℝ),
    m + cs.length ≤ d + 1 →
    evalZ (dualPolyHalfAuxZ k d m cs) x =
      (2 : ℝ) ^ d * evalR (dualPolyAux ((k : ℚ) / 2) m (cs.map (Int.cast : ℤ → ℚ))) x
  | _, [], _, _ => by simp [dualPolyHalfAuxZ, dualPolyAux, evalZ, evalR]
  | m, c :: cs, x, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalZ_dualPolyHalfAuxZ k d (m + 1) cs x (by omega)
    simp only [dualPolyHalfAuxZ, dualPolyAux, List.map_cons, evalZ_add, evalZ_scale,
      evalZ_lagPolyHalfZ, evalR_add, evalR_scale, ih]
    push_cast
    have hpow : (2 : ℝ) ^ (d - m) * (2 : ℝ) ^ m = (2 : ℝ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (c : ℝ) * (2 : ℝ) ^ (d - m) * ((2 : ℝ) ^ m * evalR (lagPoly ((k : ℚ) / 2) m) x) +
          (2 : ℝ) ^ d * evalR (dualPolyAux ((k : ℚ) / 2) (m + 1) (cs.map (Int.cast : ℤ → ℚ))) x
        = (c : ℝ) * ((2 : ℝ) ^ (d - m) * (2 : ℝ) ^ m) * evalR (lagPoly ((k : ℚ) / 2) m) x +
          (2 : ℝ) ^ d * evalR (dualPolyAux ((k : ℚ) / 2) (m + 1) (cs.map (Int.cast : ℤ → ℚ))) x := by ring
      _ = (2 : ℝ) ^ d * ((c : ℝ) * evalR (lagPoly ((k : ℚ) / 2) m) x +
          evalR (dualPolyAux ((k : ℚ) / 2) (m + 1) (cs.map (Int.cast : ℤ → ℚ))) x) := by rw [hpow]; ring

lemma evalZ_dualPolyHalfZ (k : ℕ) (p : List ℤ) (x : ℝ) :
    evalZ (dualPolyHalfZ k p) x =
      (2 : ℝ) ^ (p.length - 1) * evalR (dualPoly ((k : ℚ) / 2) (p.map (Int.cast : ℤ → ℚ))) x := by
  unfold dualPolyHalfZ dualPoly
  exact evalZ_dualPolyHalfAuxZ k (p.length - 1) 0 p x (by cases p <;> simp)

lemma evalZ_prodSqZ_nonneg (rs : List (ℤ × ℤ)) (x : ℝ) : 0 ≤ evalZ (prodSqZ rs) x := by
  induction rs with
  | nil => simp [prodSqZ, evalZ]
  | cons ab rs ih =>
    rcases ab with ⟨a, b⟩
    simp only [prodSqZ, evalZ_mul]
    exact mul_nonneg (mul_self_nonneg _) ih

lemma evalZ_nonneg_of_allNonnegZ : ∀ {p : List ℤ} {x : ℝ},
    allNonnegZ p = true → 0 ≤ x → 0 ≤ evalZ p x
  | [], _, _, _ => by simp [evalZ]
  | a :: as, x, h, hx => by
    simp only [allNonnegZ, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h.1
    have has : 0 ≤ evalZ as x := evalZ_nonneg_of_allNonnegZ h.2 hx
    simp only [evalZ]
    exact add_nonneg ha (mul_nonneg hx has)

lemma evalZ_sosZ_nonneg (rem : List ℤ) (hrem : allNonnegZ rem = true) :
    ∀ (terms : List (ℤ × ℕ × ℤ × ℤ)) {x : ℝ},
      terms.all (fun t => decide (0 ≤ t.1)) = true → 0 ≤ x → 0 ≤ evalZ (evalSOSZ rem terms) x
  | [], x, _, hx => evalZ_nonneg_of_allNonnegZ hrem hx
  | (c, e, a0, a1) :: ts, x, ht, hx => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast ht.1
    have hts := evalZ_sosZ_nonneg rem hrem ts ht.2 hx
    simp only [evalSOSZ, evalZ_add, evalZ_scale, evalZ_powX, evalZ_mul]
    exact add_nonneg (mul_nonneg hc (mul_nonneg (pow_nonneg hx e) (mul_self_nonneg _))) hts

/-- Lift any `verifyCertZ = true` certificate into `cohn_elkies_shortest_vector`. -/
theorem cohn_elkies_of_certZ {k : ℕ} (hk0 : 0 < k) (B : Basis k) (hdet : B.det ≠ 0)
    {gammaNum gammaDen p0 q0 : ℕ} (hgn : 0 < gammaNum) (hgd : 0 < gammaDen)
    (Pz : List ℤ) (Lp : ℤ) (prs : List (ℤ × ℤ)) (SP : List ℤ)
    (Lq : ℤ) (qrs : List (ℤ × ℤ)) (rem : List ℤ) (terms : List (ℤ × ℕ × ℤ × ℤ))
    (hcert : verifyCertZ k gammaNum gammaDen p0 q0 Pz Lp prs SP Lq qrs rem terms = true) :
    ∃ v : Vector k, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound gammaNum gammaDen B v := by
  unfold verifyCertZ at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hq0⟩, hPne⟩, hLp⟩, hLq⟩, hP0⟩, hQ0⟩, hSPnn⟩, hremnn⟩, htnn⟩, hPeq⟩, hQeq⟩, hineq⟩
  set P : List ℚ := Pz.map (Int.cast : ℤ → ℚ)
  set Qz : List ℤ := dualPolyHalfZ k Pz
  set d : ℕ := Pz.length - 1
  have hq0R : (0 : ℝ) < (q0 : ℝ) := Nat.cast_pos.mpr hq0
  have hx0 : (0 : ℝ) < (((p0 : ℚ) / (q0 : ℚ) : ℚ) : ℝ) := by
    push_cast; exact div_pos (Nat.cast_pos.mpr hp0) hq0R
  have hP0_eq : evalR P 0 = (Pz.headD 0 : ℝ) := by
    rw [← evalZ_eq_evalR, evalZ_zero]
  have hP0_pos : 0 < evalR P 0 := by rw [hP0_eq]; exact Int.cast_pos.mpr hP0
  have hQ0_rel : (Qz.headD 0 : ℝ) = (2 : ℝ) ^ d * evalR (dualPoly ((k : ℚ) / 2) P) 0 := by
    rw [← evalZ_zero, evalZ_dualPolyHalfZ]
  have hQ0_pos : 0 < evalR (dualPoly ((k : ℚ) / 2) P) 0 := by
    have h1 : (0 : ℝ) < (Qz.headD 0 : ℝ) := Int.cast_pos.mpr hQ0
    rw [hQ0_rel] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hPneg : ∀ x : ℝ, (((p0 : ℚ) / (q0 : ℚ) : ℚ) : ℝ) ≤ x → evalR P x ≤ 0 := by
    intro x hx
    push_cast at hx
    set v : ℝ := (q0 : ℝ) * x - (p0 : ℝ)
    have hv : 0 ≤ v := by
      have := (div_le_iff₀ hq0R).mp hx
      linarith
    have hx_eq : x = ((p0 : ℝ) + v) / (q0 : ℝ) := by
      dsimp only [v]; field_simp [hq0R.ne']; ring
    have hev := congrArg (fun l => evalZ l v) hPeq
    rw [evalZ_trim, evalZ_trim, evalZ_scale, evalZ_compAff (p0 : ℤ) (q0 : ℤ) (by exact_mod_cast hq0R.ne') Pz v hPne,
        evalZ_mul, evalZ_mul] at hev
    have hrhs_le : evalZ [0, -1] v * evalZ (prodSqZ prs) v * evalZ SP v ≤ 0 := by
      have h1 : evalZ [0, -1] v ≤ 0 := by simp [evalZ]; linarith
      have h2 : 0 ≤ evalZ (prodSqZ prs) v := evalZ_prodSqZ_nonneg prs v
      have h3 : 0 ≤ evalZ SP v := evalZ_nonneg_of_allNonnegZ hSPnn hv
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3
    rw [← hev] at hrhs_le
    have hpref : (0 : ℝ) < ((Lp : ℝ) * ((q0 : ℝ) ^ d)) := by
      have : (0 : ℝ) < (Lp : ℝ) := Int.cast_pos.mpr hLp
      positivity
    have hPz_le : evalZ Pz (((p0 : ℝ) + v) / (q0 : ℝ)) ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hprod : 0 < (Lp : ℝ) * ((q0 : ℝ) ^ d * evalZ Pz (((p0 : ℝ) + v) / (q0 : ℝ))) := by
        have : (0 : ℝ) < (Lp : ℝ) := Int.cast_pos.mpr hLp
        positivity
      have hcast : ((q0 : ℤ) : ℝ) = (q0 : ℝ) := by norm_cast
      have hpcast : ((p0 : ℤ) : ℝ) = (p0 : ℝ) := by norm_cast
      rw [hcast, hpcast] at hrhs_le
      linarith
    rw [← evalZ_eq_evalR, hx_eq]
    exact hPz_le
  have hQpos : ∀ y : ℝ, 0 ≤ y → 0 ≤ evalR (dualPoly ((k : ℚ) / 2) P) y := by
    intro y hy
    have hev := congrArg (fun l => evalZ l y) hQeq
    rw [evalZ_trim, evalZ_trim, evalZ_scale, evalZ_dualPolyHalfZ, evalZ_mul] at hev
    have hrhs_nn : 0 ≤ evalZ (prodSqZ qrs) y * evalZ (evalSOSZ rem terms) y :=
      mul_nonneg (evalZ_prodSqZ_nonneg qrs y) (evalZ_sosZ_nonneg rem hremnn terms htnn hy)
    rw [← hev] at hrhs_nn
    have hLqR : (0 : ℝ) < (Lq : ℝ) := Int.cast_pos.mpr hLq
    by_contra hlt; push Not at hlt
    have hneg : (Lq : ℝ) * ((2 : ℝ) ^ d * evalR (dualPoly ((k : ℚ) / 2) P) y) < 0 :=
      mul_neg_of_pos_of_neg hLqR (mul_neg_of_pos_of_neg (by positivity) hlt)
    linarith
  have hR : ((((p0 : ℚ) / (q0 : ℚ) : ℚ) : ℝ) / Real.pi) ^ k *
      (evalR P 0 / evalR (dualPoly ((k : ℚ) / 2) P) 0) ^ 2 <
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ (2 * k) := by
    push_cast
    have hpi : (314159265358979323846 : ℝ) / (100000000000000000000 : ℝ) < Real.pi := by
      have := Real.pi_gt_d20; norm_num at this ⊢; exact this
    have hstep1 : ((p0 : ℝ) / (q0 : ℝ) / Real.pi) ^ k <
        ((p0 : ℝ) / (q0 : ℝ) / ((314159265358979323846 : ℝ) / (100000000000000000000 : ℝ))) ^ k := by
      apply pow_lt_pow_left₀ _ (by positivity) hk0.ne'
      exact div_lt_div_of_pos_left (div_pos (Nat.cast_pos.mpr hp0) hq0R) (by positivity) hpi
    have hP0nat : (Pz.headD 0 : ℝ) = ((Pz.headD 0).toNat : ℝ) := by
      have : ((Pz.headD 0).toNat : ℤ) = Pz.headD 0 := Int.toNat_of_nonneg hP0.le
      exact_mod_cast this.symm
    have hQ0nat : (Qz.headD 0 : ℝ) = ((Qz.headD 0).toNat : ℝ) := by
      have : ((Qz.headD 0).toNat : ℤ) = Qz.headD 0 := Int.toNat_of_nonneg hQ0.le
      exact_mod_cast this.symm
    have hratio : evalR P 0 / evalR (dualPoly ((k : ℚ) / 2) P) 0 =
        (((Pz.headD 0).toNat : ℝ) * (2 : ℝ) ^ d) / ((Qz.headD 0).toNat : ℝ) := by
      have hQ0eq : evalR (dualPoly ((k : ℚ) / 2) P) 0 = ((Qz.headD 0).toNat : ℝ) / (2 : ℝ) ^ d := by
        rw [← hQ0nat, hQ0_rel]; field_simp
      rw [hP0_eq, hP0nat, hQ0eq]; field_simp
    have hQ0nat_pos : (0 : ℝ) < ((Qz.headD 0).toNat : ℝ) := by rw [← hQ0nat]; exact Int.cast_pos.mpr hQ0
    have hnat_R : ((p0 : ℝ) ^ k) * ((100000000000000000000 : ℝ) ^ k) *
        (((Pz.headD 0).toNat : ℝ) * (2 : ℝ) ^ d) ^ 2 * ((gammaDen : ℝ) ^ (2 * k)) <
        ((q0 : ℝ) ^ k) * ((314159265358979323846 : ℝ) ^ k) *
        (((Qz.headD 0).toNat : ℝ) ^ 2) * ((gammaNum : ℝ) ^ (2 * k)) := by
      exact_mod_cast hineq
    have hstep2 : ((p0 : ℝ) / (q0 : ℝ) / ((314159265358979323846 : ℝ) / (100000000000000000000 : ℝ))) ^ k *
        ((((Pz.headD 0).toNat : ℝ) * (2 : ℝ) ^ d) / ((Qz.headD 0).toNat : ℝ)) ^ 2 <
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ (2 * k) := by
      have hden_pos : (0 : ℝ) < ((q0 : ℝ) ^ k) * ((314159265358979323846 : ℝ) ^ k) *
          (((Qz.headD 0).toNat : ℝ) ^ 2) * ((gammaDen : ℝ) ^ (2 * k)) := by
        have hgdR : (0 : ℝ) < (gammaDen : ℝ) := Nat.cast_pos.mpr hgd
        positivity
      have hgdR : (0 : ℝ) < (gammaDen : ℝ) := Nat.cast_pos.mpr hgd
      rw [div_pow, div_pow, div_pow, div_pow, div_pow]
      have hrewrite : ((p0 : ℝ) ^ k / (q0 : ℝ) ^ k / ((314159265358979323846 : ℝ) ^ k / (100000000000000000000 : ℝ) ^ k)) *
          ((((Pz.headD 0).toNat : ℝ) * (2 : ℝ) ^ d) ^ 2 / ((Qz.headD 0).toNat : ℝ) ^ 2) =
          (((p0 : ℝ) ^ k) * ((100000000000000000000 : ℝ) ^ k) * (((Pz.headD 0).toNat : ℝ) * (2 : ℝ) ^ d) ^ 2) /
          (((q0 : ℝ) ^ k) * ((314159265358979323846 : ℝ) ^ k) * (((Qz.headD 0).toNat : ℝ) ^ 2)) := by
        field_simp [hq0R.ne', hQ0nat_pos.ne']
      rw [hrewrite, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ((p0 : ℝ) / (q0 : ℝ) / Real.pi) ^ k * (evalR P 0 / evalR (dualPoly ((k : ℚ) / 2) P) 0) ^ 2
        < ((p0 : ℝ) / (q0 : ℝ) / ((314159265358979323846 : ℝ) / (100000000000000000000 : ℝ))) ^ k *
          (evalR P 0 / evalR (dualPoly ((k : ℚ) / 2) P) 0) ^ 2 :=
          mul_lt_mul_of_pos_right hstep1 (by positivity)
      _ = ((p0 : ℝ) / (q0 : ℝ) / ((314159265358979323846 : ℝ) / (100000000000000000000 : ℝ))) ^ k *
          ((((Pz.headD 0).toNat : ℝ) * (2 : ℝ) ^ d) / ((Qz.headD 0).toNat : ℝ)) ^ 2 := by rw [hratio]
      _ < ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ (2 * k) := hstep2
  exact cohn_elkies_shortest_vector hk0 B hdet P ((p0 : ℚ) / (q0 : ℚ)) hx0 hP0_pos hQ0_pos hPneg hQpos hgn hgd hR

/-! ## 2. Exact Certificates for `k = 1..8` (`γ = 177 / 125 = 1.416`) -/

private def ceP_2 : List ℤ := [2, -1]
private def cePrs_2 : List (ℤ × ℤ) := []
private def ceSP_2 : List ℤ := [1]
private def ceQrs_2 : List (ℤ × ℤ) := []
private def ceRem_2 : List ℤ := [2, 2]
private def ceTerms_2 : List (ℤ × ℕ × ℤ × ℤ) := []

private theorem ce_cert_ok_2 :
    verifyCertZ 2 177 125 2 1 ceP_2 1 cePrs_2 ceSP_2 1 ceQrs_2 ceRem_2 ceTerms_2 = true := by
  decide

private theorem cohn_elkies_dim2 (B : Basis 2) (hdet : B.det ≠ 0) :
    ∃ v : Vector 2, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_2 1 cePrs_2 ceSP_2 1 ceQrs_2 ceRem_2 ceTerms_2 ce_cert_ok_2

private def ceP_3 : List ℤ := [3, -1]
private def cePrs_3 : List (ℤ × ℤ) := []
private def ceSP_3 : List ℤ := [1]
private def ceQrs_3 : List (ℤ × ℤ) := []
private def ceRem_3 : List ℤ := [3, 2]
private def ceTerms_3 : List (ℤ × ℕ × ℤ × ℤ) := []

private theorem ce_cert_ok_3 :
    verifyCertZ 3 177 125 3 1 ceP_3 1 cePrs_3 ceSP_3 1 ceQrs_3 ceRem_3 ceTerms_3 = true := by
  decide

private theorem cohn_elkies_dim3 (B : Basis 3) (hdet : B.det ≠ 0) :
    ∃ v : Vector 3, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_3 1 cePrs_3 ceSP_3 1 ceQrs_3 ceRem_3 ceTerms_3 ce_cert_ok_3

private def ceP_4 : List ℤ := [7, -2]
private def cePrs_4 : List (ℤ × ℤ) := []
private def ceSP_4 : List ℤ := [2]
private def ceQrs_4 : List (ℤ × ℤ) := []
private def ceRem_4 : List ℤ := [6, 4]
private def ceTerms_4 : List (ℤ × ℕ × ℤ × ℤ) := []

private theorem ce_cert_ok_4 :
    verifyCertZ 4 177 125 7 2 ceP_4 1 cePrs_4 ceSP_4 1 ceQrs_4 ceRem_4 ceTerms_4 = true := by
  decide

private theorem cohn_elkies_dim4 (B : Basis 4) (hdet : B.det ≠ 0) :
    ∃ v : Vector 4, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_4 1 cePrs_4 ceSP_4 1 ceQrs_4 ceRem_4 ceTerms_4 ce_cert_ok_4

private def ceP_5 : List ℤ := [4, -1]
private def cePrs_5 : List (ℤ × ℤ) := []
private def ceSP_5 : List ℤ := [1]
private def ceQrs_5 : List (ℤ × ℤ) := []
private def ceRem_5 : List ℤ := [3, 2]
private def ceTerms_5 : List (ℤ × ℕ × ℤ × ℤ) := []

private theorem ce_cert_ok_5 :
    verifyCertZ 5 177 125 4 1 ceP_5 1 cePrs_5 ceSP_5 1 ceQrs_5 ceRem_5 ceTerms_5 = true := by
  decide

private theorem cohn_elkies_dim5 (B : Basis 5) (hdet : B.det ≠ 0) :
    ∃ v : Vector 5, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_5 1 cePrs_5 ceSP_5 1 ceQrs_5 ceRem_5 ceTerms_5 ce_cert_ok_5

private def ceP_6 : List ℤ := [74606, -47085, 8700, -500]
private def cePrs_6 : List (ℤ × ℤ) := [(-45, 2)]
private def ceSP_6 : List ℤ := [125]
private def ceQrs_6 : List (ℤ × ℤ) := []
private def ceRem_6 : List ℤ := [62008, 59880, 9600, 4000]
private def ceTerms_6 : List (ℤ × ℕ × ℤ × ℤ) := []

private theorem ce_cert_ok_6 :
    verifyCertZ 6 177 125 14 5 ceP_6 1 cePrs_6 ceSP_6 1 ceQrs_6 ceRem_6 ceTerms_6 = true := by
  decide

private theorem cohn_elkies_dim6 (B : Basis 6) (hdet : B.det ≠ 0) :
    ∃ v : Vector 6, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_6 1 cePrs_6 ceSP_6 1 ceQrs_6 ceRem_6 ceTerms_6 ce_cert_ok_6

private def ceP_7 : List ℤ := [186956100244150727666802003092239083207, -143810277202258462664970591261078391590, 240050955110102769572718047699792303730, -164268401841890403861102039730606745100, 62773538210549587318361745327058653135, -14046689488805930838840543071072113982, 1811352113824943784045018856337517928, -131105748286784247092897875287715536, 4926745600531867207439476934291248, -74631108481512021314765979398240]
private def cePrs_7 : List (ℤ × ℤ) := [(-53, 1), (-113, 1)]
private def ceSP_7 : List ℤ := [507708093432973966741355684551166759040, 34941603020125273395981791079089748480, 1003517399614169384713486931744492160, 13795830661558985936582483248600320, 74631108481512021314765979398240]
private def ceQrs_7 : List (ℤ × ℤ) := [(-6, 1), (-12, 1)]
private def ceRem_7 : List ℤ := [13828983536143411902709426939131995136, 13034962154354531721694354598374140928, 3404769753297846855120394807905861632, 1385988372469986767485579905147092992, 0, 9832446718164431698510152628871168]
private def ceTerms_7 : List (ℤ × ℕ × ℤ × ℤ) := [(28378680824369723214650028823027712, 3, 1, -1)]

private theorem ce_cert_ok_7 :
    verifyCertZ 7 177 125 57 10 ceP_7 1 cePrs_7 ceSP_7 1 ceQrs_7 ceRem_7 ceTerms_7 = true := by
  decide

private theorem cohn_elkies_dim7 (B : Basis 7) (hdet : B.det ≠ 0) :
    ∃ v : Vector 7, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_7 1 cePrs_7 ceSP_7 1 ceQrs_7 ceRem_7 ceTerms_7 ce_cert_ok_7

private def ceP_8 : List ℤ := [33711179675113115360680124241973254753219053824482374492379830469691074108156542072138553905870143249933611452941901227057090484321007465367467133241908693652977933211299918897486540502864876325271530761718750, 2096297320966559657496130557099419423162666756682574929554556098960876675613452480284197408903940525658319865798559927467320732405892254720586530154741776966288822406387602382135149876985624858360588037109375, 11343132988759908248807191371313326425472395100169633614328843686618635671436998782633471574765140164558207134932951653486575056094841282196472030632117993147923016266991992722757563961808549201364365539062500, -17033362206424871185739492198596670921560720200394283694400780528477980664543082846543629081649119828208880070682921574960753849243595972080288179633222704327344867093037827473434225820468065438750205402812500, 18738251052324604895618833376461782322040839121789665001847365095583363023246046118328359496795401997771738656075765550766586675230279338560386372870618441515855350478099873512655024518255235197028397533950000, -14014915582169041640957263893679455558616827782930189435423405074271906274246524438566518076929718442817041139006789148429668967590005771952041418004315337581872964388625199758410815672457907964544775698285250, 7333439454774283154538923286117796335757786228875505162716532518933284093726157582488822906494503107816364081671705690543835634856381135664476335748569841439834418969436256339539754196116679748980835482463460, -2786292748863105726185025449310192355784176450236571943723432706689010384066708345157728640509885792374457748143932512993624101081391517923605351873421986872126833787371562417169806320558156522647039174358836, 787793444776606849169614141252288830281376826161854075660079193551498212020019895475373900358437222853606983154742749638789718185357316982728196957975884652706398308480439180102920256627566397844671940427234, -168788201029429924600355187780597923297795962153434818656173486627194074889489068313242481086350897723931186279242067198605255795077286763619956429925971023971474489498734098716048824017104130873185787210573, 27758750492623837499434050514936912228685793644006990764009511304363986958923638477883901809178758232345712093096914726682768030893134856160875899601522474289241797153084029595579354835869950519592469183304, -3533696080442989081805365457098212294628561883985515928383121872504301868665721105868656333269573240735213998777474008367185106395286588101683151280332848402452481205990792916140737460004539858633748229368, 349778905946610299375934154376585763573680836210323101366234295909013917144601322632776745816740377321359421988959228457127165236104992134428982451486829153717767853603663883246453995231143628191863132800, -26942978668347626989041571800729216278425541451244518917413490728708458902093356939084150373168672773084325316010246765436282796109366738903507441555308191854388121106141088391481334692817808360822159984, 1610059497914065988983565711585551156975053772434883308867003317751757108577236168860794593461105813596424717855904328891719880645537427460620429873998777654719394415024879286409004049121157541301073152, -74078282862287388977715553508679744894524924069666972202478215725965274014799960487625902460416441690370798146414339156075644133074869560256329368589902200930860508648320087117593425561528019196252416, 2589498761124958362547077026570827272122245344598378566158198388588428143310992345492993233080712239862911911835561650977003306302174807881052440940918890679259780544251334672965110292830834606510592, -67311181427594121666202465851148538367853627050197644589605545292028850865439458228300360386199556783760345333077373077380821873564163116959378305992130921330553812526525666376241902796557064555264, 1256811639676616408464307886151518230353201549263220599432562942429290095824623280330760845069992569021002556916230497259309545150671447145965233700010073806406245204676357138064885065299057027072, -15894666328307590522976104210968499390159146212849830884740908889110111603086000068678493537922298188304144414071933088100776978079897140676022590404907673733273122318979637389576010103309547520, 121683910632260497744112696348111043007230456608880919915828266374724001772910990267381014204814875885836792955122405429982168539949447158303450669013308058134978889031185558157099479266508800, -425089273704009073627218646406405193960870454921126698199703167909088649296491548594455965953265461636368317804386408740467559523518432013481007820199043875105008914621470172980490775040000]
private def cePrs_8 : List (ℤ × ℤ) := [(-309, 2), (-317, 1), (-467, 1), (-1259, 2), (-1559, 2)]
private def ceSP_8 : List ℤ := [53079004077646518966266462185711668758579115101840884803940476593619676467981124870606658567377252932223605330754524824541833100595613105633897810615322412258957493320187089839964155161773390651689118445980625, 1959850440117187421280206272128614051599133180791250622815138219062381579801595953676785976182682786781340634740708034942589191669583432099464900135882569620824961111145123391377751245648951429037374348900000, 35456473139885374619499430273396509086257204806085064180749181218350434473535631552510480086058639438464182864500056679800399286394241330548371481873338960382748575714906124391719068813609531795254878156250, 416105764578618575036527851979961355615758205960346284240223834433477884023854969686610457360853384326596380269685704217884813712606712290162388743448482729821084020259085722782531105931348721346767487500, 3548333843853625497505217858903587576002859378233445581028386745648992199957058325884378643951456089726660266899212693757587793002491942469055630812440927521799791530248318645171941996667140412774803125, 23603074121197319801398798086988318781735718182654170368026020254483070250800873018136332298549267988619312094736335812055674729358330626626533588627999609987449809293594177469393605549584352732422500, 130197329479568545517074395876293442846620189964216480647477026651957043364435651805921552680563490505252791242882391094804285085123469085999982670872963105723445882421292744991393862054562045237500, 611890201994545119112486510584213436377547248462720920076640655564384387417099690906510686566782300589414526612746989609822496241837632017928213785986620613429566434081106936728320621050972500000, 2288740290850707822398390985125180547541169322016429746279275679743134524701818937483288666369260587765620773132976850539182743534362637526964727592978582124869271222751425064855223257520350000, 5689727880995504115188837577371074125432711563452581793414294141991051601406437846919535938486628858535929792007627460747067827550265886975578889655034954966280690735659399096331024980200000, 6642019901625141775425291350100081155638600858142604659370361998579510145257680446788374468019772838068254965693537636569805617554975500210640747190610060548515764290960471452820168360000]
private def ceQrs_8 : List (ℤ × ℤ) := [(-63, 10), (-25, 2), (-19, 1), (-25, 1), (-63, 2)]
private def ceRem_8 : List ℤ := [161385866937697234648111999164300310586775955310504921249892517866307281658489066423369383240706103372441953705832466310659395845314612590975025992884446752453826749618267737584147144937808244454195200, 196849499365780127232218027324765609826391232230769117566494095294463451881861524041209380875663921245394513873304258882264301491807920444107157467637294139685913946852115117075804949864174630207488000, 90351113759993940840199488131856230356778172752589117430530308400172708446767929814699942583703761870748348097589020144653241009405945407669904051682433392910918129641632449566650139836981173026816000, 27498072559176454103412354191570498909585187628389830902776622230886717798147569754140093978373343436254269230052293684223599613094336594325397968637187751773925726560712949227975634704411724244582400, 4296424934634878994972854081361229848197217449169077711660218833559292086538300031679673920596547529144379871212510407079372925237721741407962002192187782764737082942317977504356046788659882806476800, 1215133489438467655180459078241294776041849233215134992346430978511843189248806424222053442792340251205445507697403841568258153837133910723421674508054614572225182188951528362215483164055055808593920, 0, 4999760698855572340097300645583458730720365578101011094383174329073085903638571579939654591927988389716419083584172187923797517644284985477579997462307087951675522708286844144881797724341927936000, 0, 46595304723690670624892556483669959789105596284652260226724929380117219436684675478773974720122364879519731635538681441041945433496551505389910919439860564850706004269271807651269583535677112320, 0, 756010951340261190398227435976630696412239187739054445630261482710792234050718561807211099141827420353488196697192605754556849712737645656601577935747706868704777657455849065393736879389540352]
private def ceTerms_8 : List (ℤ × ℕ × ℤ × ℤ) := [(2029854112806332674525112685112386382729721425632041483691313198498211137978768451061415519329493109026615210865634162566971348380592750386947554914708747071183408765407417860251207463912603648, 9, 20, -1), (608321332475679508354962215719288636385175598694612874259317549339133749341573489990707515053133264289849493327372450561384928071126264208172093685068600086655579911941665625762697939142553108480, 7, 10, -1), (23093625547135874149987058124327210270585232855465259879467970565331747755492643973894646935383635734234110156242683743249721575397673436734171840593090063334850212784681115954944790661209653248000, 5, 4, -1)]

private theorem ce_cert_ok_8 :
    verifyCertZ 8 177 125 158 25 ceP_8 1 cePrs_8 ceSP_8 5 ceQrs_8 ceRem_8 ceTerms_8 = true := by
  decide

private theorem cohn_elkies_dim8 (B : Basis 8) (hdet : B.det ≠ 0) :
    ∃ v : Vector 8, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v :=
  cohn_elkies_of_certZ (by decide) B hdet (by decide) (by decide)
    ceP_8 1 cePrs_8 ceSP_8 5 ceQrs_8 ceRem_8 ceTerms_8 ce_cert_ok_8

private theorem cohn_elkies_dim1 (B : Basis 1) (hdet : B.det ≠ 0) :
    ∃ v : Vector 1, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v := by
  refine ⟨fun r => B r 0, ?_, ⟨fun _ => 1, fun r => by simp⟩, ?_⟩
  · intro hv0
    apply hdet
    have h00 : B 0 0 = 0 := congrFun hv0 0
    simp [h00]
  · unfold HermiteLengthBound squaredNorm
    have hdet1 : B.det = B 0 0 := Matrix.det_fin_one B
    rw [hdet1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Int.cast_pow,
      Nat.cast_one, inv_one, Real.rpow_one, Real.sqrt_sq_eq_abs]
    have habs : 0 ≤ |(B 0 0 : ℝ)| := abs_nonneg _
    nlinarith

/-- Master Cohn–Elkies theorem for all `1 ≤ k ≤ 8` with `γ = 177 / 125 = 1.416`! -/
theorem cohn_elkies_dim8_bound {k : ℕ} (hk0 : 0 < k) (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0) :
    ∃ v : Vector k, v ≠ 0 ∧ InLattice B v ∧ HermiteLengthBound 177 125 B v := by
  match k, hk0, hk8, B, hdet with
  | 1, _, _, B, hdet => exact cohn_elkies_dim1 B hdet
  | 2, _, _, B, hdet => exact cohn_elkies_dim2 B hdet
  | 3, _, _, B, hdet => exact cohn_elkies_dim3 B hdet
  | 4, _, _, B, hdet => exact cohn_elkies_dim4 B hdet
  | 5, _, _, B, hdet => exact cohn_elkies_dim5 B hdet
  | 6, _, _, B, hdet => exact cohn_elkies_dim6 B hdet
  | 7, _, _, B, hdet => exact cohn_elkies_dim7 B hdet
  | 8, _, _, B, hdet => exact cohn_elkies_dim8 B hdet

/-- Corollary: any nonzero lattice vector `v_out` minimizing `squaredNorm` over all nonzero lattice
    vectors (or over all nonzero lattice vectors with `squaredNorm ≤ squaredNorm (col0 B)`)
    automatically satisfies `HermiteLengthBound 177 125 B v_out`! -/
theorem hermite_bound_of_shortest {k : ℕ} (hk0 : 0 < k) (hk8 : k ≤ 8) (B : Basis k) (hdet : B.det ≠ 0)
    (v_out : Vector k) (hmin : ∀ v : Vector k, v ≠ 0 → InLattice B v → squaredNorm v_out ≤ squaredNorm v) :
    HermiteLengthBound 177 125 B v_out := by
  obtain ⟨v, hv_ne, hv_lat, hv_bd⟩ := cohn_elkies_dim8_bound hk0 hk8 B hdet
  unfold HermiteLengthBound at hv_bd ⊢
  have hle : (squaredNorm v_out : ℝ) ≤ (squaredNorm v : ℝ) := Int.cast_le.mpr (hmin v hv_ne hv_lat)
  exact le_trans (Real.sqrt_le_sqrt hle) hv_bd

end HermiteSVP.LLL.CohnElkies
