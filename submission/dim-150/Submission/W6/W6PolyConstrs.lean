import Submission.W6.W6PolyPure
import Submission.W6.W6PolyFast

/-!
# Wave-6 Pure-`Nat` `Dm-2HKZ` Polytope Constraint Builder & Soundness (`W6PolyConstrs`)

100% pure-`Nat` O(1)-literal decision trees (`pow64Lit`, `prefSumLit`, `lnGbHiLit`, `lnGbLoLit`, `fastRange'`):
1. `lnGbCENat160Lo_spec`: exact verified lower bound on `Real.log (gammaBarRatCE160 d)` for `1 ≤ d ≤ 160`.
2. `lnGbHiLit_eq_all`: O(1) `match Nat.blt` replacement for `lnGbCENat160` (`18×` faster `gsIterUQ24`!).
3. `mkDm2HkzPolyConstrs_valid`: EVERY constraint emitted by `mkDm2HkzPolyConstrs` satisfies
   `PolyConstrsValid s constrs z` for any normalized Gram-Schmidt log-vector `z` satisfying `W6BlockHyp`.
4. `mkStepFn_valid`: `∀ i < s - 1, z i - z (i + 1) ≤ (mkStepFn b_prev m_split i : ℝ) / (D24 : ℝ)`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W6.PolyConstrs

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem
open HermiteSVP.W6.PolyFast

/-! ## Section 1: O(1) Verified Tables for `ln(gammaBarRatCE160 d)` (`d = 0..160`) -/

private def checkLnGbLoAll : Bool :=
  (List.range' 1 160).all fun d =>
    expMulCheckNat 1 (lnGbLoLit d) D24 (gammaBarCENum160 d) 100000

private theorem checkLnGbLoAll_true : checkLnGbLoAll = true := by decide

theorem lnGbCENat160Lo_spec {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 160) :
    (lnGbCENat160Lo d : ℝ) / (D24 : ℝ) ≤ Real.log ((gammaBarRatCE160 d : Rat) : ℝ) := by
  have hmem : d ∈ List.range' 1 160 := by
    rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩
  have hchk := List.all_eq_true.mp checkLnGbLoAll_true d hmem
  have hexp := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul] at hexp
  have hrat : ((gammaBarRatCE160 d : Rat) : ℝ) = (gammaBarCENum160 d : ℝ) / (100000 : ℝ) := by
    unfold gammaBarRatCE160; push_cast; rfl
  rw [hrat]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private def checkLnGbHiLitAll : Bool :=
  (List.range 161).all fun d => Nat.beq (lnGbHiLit d) (lnGbCENat160 d)

private theorem checkLnGbHiLitAll_true : checkLnGbHiLitAll = true := by decide

theorem lnGbHiLit_eq {d : Nat} (hd : d ≤ 160) : lnGbHiLit d = lnGbCENat160 d :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp checkLnGbHiLitAll_true d (List.mem_range.mpr (by omega)))

theorem lnGbHiLit_eq_all (d : Nat) : lnGbHiLit d = lnGbCENat160 d := by
  by_cases hd : d ≤ 160
  · exact lnGbHiLit_eq hd
  · have h1 : lnGbHiLit d = 0 := by
      unfold lnGbHiLit
      have hlt : LN_HI_PACK < Nat.pow B36 161 := by decide
      have hle : Nat.pow B36 161 ≤ Nat.pow B36 d := by
        have hB : 1 ≤ B36 := by unfold B36; omega
        simpa [Nat.pow_eq] using Nat.pow_le_pow_right hB (show 161 ≤ d by omega)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle)]
      simp
    have h2 : lnGbCENat160 d = 0 := by
      unfold lnGbCENat160
      have hgt96 : ¬ d ≤ 96 := by omega
      simp only [hgt96, ↓reduceIte]
      rcases d with _ | _ | d' <;> first | omega | (
        have hgt : 160 < d' + 2 := by omega
        -- For d > 160, every branch 97..160 is skipped
        split <;> omega)
    rw [h1, h2]

/-! ## Section 2: Fixed Pure-`Nat` Q24 Constants & `O(T * s)` `gsIterUQ24` Recursion -/

private theorem mkPolyInt_rhsInt (p n : Nat) (r : Int) :
    (mkPolyInt p n r).rhsInt = r := by
  cases r with
  | ofNat k => simp [mkPolyInt, PolyConstraint.rhsInt]
  | negSucc k => unfold mkPolyInt PolyConstraint.rhsInt; dsimp only; omega

theorem fastMin_eq (a b : Nat) : fastMin a b = min a b := by
  unfold fastMin
  cases h : Nat.ble a b with
  | true => dsimp only; have := Nat.le_of_ble_eq_true h; omega
  | false =>
    dsimp only
    have : b < a := by
      by_contra h1; exact absurd (Nat.ble_eq_true_of_le (show a ≤ b by omega)) (by rw [h]; decide)
    omega

/-! ## Section 3: Exact Soundness Proofs for `mkDm2HkzPolyConstrs` -/

private theorem sum_base64_lt {s : Nat} {a : Nat → Nat} (hb : ∀ j < s, a j < BASE64) :
    ∑ j ∈ Finset.range s, a j * BASE64 ^ j < BASE64 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun j hj => hb j (by omega))
    have h2 : a k ≤ BASE64 - 1 := by have := hb k (by omega); omega
    have h3 : a k * BASE64 ^ k ≤ (BASE64 - 1) * BASE64 ^ k := Nat.mul_le_mul_right _ h2
    have h4 : BASE64 ^ k + (BASE64 - 1) * BASE64 ^ k = BASE64 ^ k * BASE64 := by
      have hB : 1 ≤ BASE64 := by unfold BASE64; omega
      zify [hB]; ring
    omega

private theorem prefSum_sub_eq_sum {s a b : Nat} (hab : a ≤ b) (hbs : b ≤ s) :
    (∑ j ∈ Finset.range b, BASE64 ^ j) - (∑ j ∈ Finset.range a, BASE64 ^ j) =
      ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j := by
  have hsub : ∑ j ∈ Finset.range b, BASE64 ^ j =
      (∑ j ∈ Finset.range a, BASE64 ^ j) + ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j := by
    have h1 : ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j =
        ∑ j ∈ Finset.range b, (if a ≤ j then BASE64 ^ j else 0) := by
      rw [← Finset.sum_subset (Finset.range_mono hbs)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : j < b := Finset.mem_range.mp hj
        by_cases hja : a ≤ j <;> simp [hja, hjb]
      · intro j _ hnb
        have hge : ¬ j < b := fun h => hnb (Finset.mem_range.mpr h)
        simp [hge]
    have h2 : ∑ j ∈ Finset.range a, BASE64 ^ j =
        ∑ j ∈ Finset.range b, (if a ≤ j then 0 else BASE64 ^ j) := by
      rw [← Finset.sum_subset (Finset.range_mono hab)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j < a := Finset.mem_range.mp hj
        simp [show ¬ a ≤ j by omega]
      · intro j _ hna
        have hge : a ≤ j := by by_contra h; exact hna (Finset.mem_range.mpr (by omega))
        simp [hge]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : a ≤ j <;> simp [hja]
  omega

theorem polyConstr_of_ranges {s c1 a1 b1 c2 a2 b2 : Nat} {rhsQ24 : Int} {z : Nat → ℝ}
    (hc1 : c1 ≤ MAX_COEFF_VAL) (hc2 : c2 ≤ MAX_COEFF_VAL)
    (ha1 : a1 ≤ b1) (hb1 : b1 ≤ s) (ha2 : a2 ≤ b2) (hb2 : b2 ≤ s)
    (hineq : (c1 : ℝ) * (∑ j ∈ Finset.Ico a1 b1, z j) -
             (c2 : ℝ) * (∑ j ∈ Finset.Ico a2 b2, z j) ≤ (rhsQ24 : ℝ) / (D24 : ℝ)) :
    let posP := c1 * ((∑ j ∈ Finset.range b1, BASE64 ^ j) - (∑ j ∈ Finset.range a1, BASE64 ^ j))
    let negP := c2 * ((∑ j ∈ Finset.range b2, BASE64 ^ j) - (∑ j ∈ Finset.range a2, BASE64 ^ j))
    posP < BASE64 ^ s ∧ negP < BASE64 ^ s ∧
    (∀ j < s, polyDigit posP j ≤ MAX_COEFF_VAL ∧ polyDigit negP j ≤ MAX_COEFF_VAL) ∧
    evalPoly s posP negP z ≤ (rhsQ24 : ℝ) / (D24 : ℝ) := by
  have hmax_lt : MAX_COEFF_VAL < BASE64 := by unfold MAX_COEFF_VAL BASE64; omega
  let pFn : Nat → Nat := fun j => if a1 ≤ j ∧ j < b1 then c1 else 0
  let nFn : Nat → Nat := fun j => if a2 ≤ j ∧ j < b2 then c2 else 0
  have hp_eq : c1 * ((∑ j ∈ Finset.range b1, BASE64 ^ j) - (∑ j ∈ Finset.range a1, BASE64 ^ j)) =
      ∑ j ∈ Finset.range s, pFn j * BASE64 ^ j := by
    rw [prefSum_sub_eq_sum ha1 hb1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [pFn]; by_cases h : a1 ≤ j ∧ j < b1 <;> simp [h]
  have hn_eq : c2 * ((∑ j ∈ Finset.range b2, BASE64 ^ j) - (∑ j ∈ Finset.range a2, BASE64 ^ j)) =
      ∑ j ∈ Finset.range s, nFn j * BASE64 ^ j := by
    rw [prefSum_sub_eq_sum ha2 hb2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [nFn]; by_cases h : a2 ≤ j ∧ j < b2 <;> simp [h]
  have hp_le : ∀ j < s, pFn j ≤ MAX_COEFF_VAL := fun j _ => by dsimp only [pFn]; split <;> omega
  have hn_le : ∀ j < s, nFn j ≤ MAX_COEFF_VAL := fun j _ => by dsimp only [nFn]; split <;> omega
  have hp_lt : ∀ j < s, pFn j < BASE64 := fun j hj => lt_of_le_of_lt (hp_le j hj) hmax_lt
  have hn_lt : ∀ j < s, nFn j < BASE64 := fun j hj => lt_of_le_of_lt (hn_le j hj) hmax_lt
  dsimp only
  rw [hp_eq, hn_eq]
  refine ⟨sum_base64_lt hp_lt, sum_base64_lt hn_lt, ?_, ?_⟩
  · intro j hj
    rw [polyDigit_sum_base hp_lt j hj, polyDigit_sum_base hn_lt j hj]
    exact ⟨hp_le j hj, hn_le j hj⟩
  · unfold evalPoly
    have hterm : ∀ j ∈ Finset.range s,
        (((polyDigit (∑ i ∈ Finset.range s, pFn i * BASE64 ^ i) j : Int) -
          (polyDigit (∑ i ∈ Finset.range s, nFn i * BASE64 ^ i) j : Int) : Int) : ℝ) * z j =
        (pFn j : ℝ) * z j - (nFn j : ℝ) * z j := by
      intro j hj
      have hj_lt : j < s := Finset.mem_range.mp hj
      rw [polyDigit_sum_base hp_lt j hj_lt, polyDigit_sum_base hn_lt j hj_lt]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hico : ∀ (c a b : Nat), a ≤ b → b ≤ s →
        ∑ j ∈ Finset.range s, ((if a ≤ j ∧ j < b then c else 0 : Nat) : ℝ) * z j =
        (c : ℝ) * ∑ j ∈ Finset.Ico a b, z j := by
      intro c a b hab hbs
      rw [Finset.mul_sum]
      have hsub : Finset.Ico a b ⊆ Finset.range s := fun j hj =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbs)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h := Finset.mem_Ico.mp hj; simp [h.1, h.2]
      · intro j _ hni
        have h : ¬ (a ≤ j ∧ j < b) := fun hh => hni (Finset.mem_Ico.mpr hh)
        simp [h]
    rw [hico c1 a1 b1 ha1 hb1, hico c2 a2 b2 ha2 hb2]
    exact hineq

/-- Exact hypotheses satisfied by normalized Gram-Schmidt log-vector `z` of a `Dm-2HKZ` block. -/
structure W6BlockHyp (s b_prev m_split : Nat) (isTop : Bool)
    (t0Q24 : Int) (t1Opt : Option Int) (T_inner : Nat) (z : Nat → ℝ) : Prop where
  hs_pos : 2 ≤ s
  hs_le  : s ≤ 160
  hm_bounds : b_prev ≠ 2 → 1 ≤ m_split ∧ m_split < s
  hprefix : ∀ r, 1 ≤ r → r < s →
    - (∑ j ∈ Finset.Ico 0 r, z j) ≤
      ((r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)
  hlll_base : b_prev = 2 → ∀ i < s - 1, z i - z (i + 1) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)
  hsplit_U : b_prev ≠ 2 →
    ((s - m_split : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m_split, z j) -
    (m_split : ℝ) * (∑ j ∈ Finset.Ico m_split s, z j) ≤
      ((s : Int) * ((gsIterUQ24 s b_prev T_inner).getD m_split 0 : Int) : ℝ) / (D24 : ℝ)
  hlovasz_lo : b_prev ≠ 2 → ∀ i < m_split - 1, z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hlovasz_hi : b_prev ≠ 2 → ∀ i, m_split ≤ i → i < s - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hce_lo : b_prev ≠ 2 → ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hce_hi : b_prev ≠ 2 → ∀ i, m_split ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hbdry_lll : b_prev ≠ 2 → z (m_split - 1) - z m_split ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)
  htop_sum : isTop = true → ∑ j ∈ Finset.Ico 0 s, z j = 0
  hinner_tail : isTop = false → z (s - 1) ≤ (((lnGbCENat160 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ)
  hinner_t0 : isTop = false → -(∑ j ∈ Finset.Ico 0 s, z j) ≤ ((-(s : Int) * t0Q24 : Int) : ℝ) / (D24 : ℝ)
  hinner_t1 : isTop = false → ∀ t1, t1Opt = some t1 →
    (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * t1 : Int) : ℝ) / (D24 : ℝ)

private theorem ico_succ_self (i : Nat) : Finset.Ico i (i + 1) = {i} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega

private theorem pow_eq_range_diff (i : Nat) :
    BASE64 ^ i = (∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - (∑ j ∈ Finset.range i, BASE64 ^ j) := by
  rw [Finset.sum_range_succ]; omega

/-- Master Soundness: EVERY constraint in `mkDm2HkzPolyConstrs` is `PolyConstrsValid`! -/
theorem mkDm2HkzPolyConstrs_valid {s b_prev m_split : Nat} {isTop : Bool}
    {t0Q24 : Int} {t1Opt : Option Int} {T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split isTop t0Q24 t1Opt T_inner z) :
    PolyConstrsValid s (mkDm2HkzPolyConstrs s b_prev m_split isTop t0Q24 t1Opt T_inner) z := by
  have hs160 := hyp.hs_le
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  let hP : PolyConstraint → Prop := fun c =>
    c.posPoly < BASE64 ^ s ∧ c.negPoly < BASE64 ^ s ∧
    (∀ j < s, polyDigit c.posPoly j ≤ MAX_COEFF_VAL ∧ polyDigit c.negPoly j ≤ MAX_COEFF_VAL) ∧
    evalPoly s c.posPoly c.negPoly z ≤ (c.rhsInt : ℝ) / (D24 : ℝ)
  have hfold_cons : ∀ {α : Type} (ls : List α) (f : α → PolyConstraint) (init : List PolyConstraint),
      (∀ c ∈ init, hP c) → (∀ x ∈ ls, hP (f x)) →
      ∀ c ∈ ls.foldl (fun acc x => f x :: acc) init, hP c := by
    intro α ls f
    induction ls with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hf
      simp only [List.foldl_cons]
      apply ih (f x :: init)
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hf x (List.mem_cons_self ..)
        · exact hi c hc'
      · intro y hy; exact hf y (List.mem_cons_of_mem x hy)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      hP { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := rhs, rhsNeg := 0 } := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self] using hle)
    have hp1 : pow64Lit i = 1 * ((∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - ∑ j ∈ Finset.range i, BASE64 ^ j) := by
      rw [hpow i (by omega), one_mul, pow_eq_range_diff]
    have hp2 : pow64Lit (i + 1) = 1 * ((∑ j ∈ Finset.range (i + 2), BASE64 ^ j) - ∑ j ∈ Finset.range (i + 1), BASE64 ^ j) := by
      rw [hpow (i + 1) (by omega), one_mul, pow_eq_range_diff]
    dsimp only [hP, PolyConstraint.rhsInt]; rw [hp1, hp2]; simpa using h1
  -- 1. Prefix constraints
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  have hacc1 : ∀ c ∈ acc1, hP c := by
    apply hfold_cons _ _ [] (fun _ h => by cases h)
    intro r hr
    have ⟨hr1, hrs⟩ := mem_fastRange' hr
    have hrs' : r < s := by have := hyp.hs_pos; omega
    have hrhs_eq : ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int) =
        (r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) := by
      dsimp only [lgsLoNat, EPS_TOP_Q24, EPS_TOP_LO_Q24, lnGbCENat160Lo]
      rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
      (c2 := 1) (a2 := 0) (b2 := r)
      (rhsQ24 := ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int))
      (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le s) (Nat.zero_le r) (by omega)
      (by rw [hrhs_eq]; simpa using hyp.hprefix r hr1 hrs')
    dsimp only [hP, PolyConstraint.rhsInt]
    rw [hpref r (by omega)]; simpa using h1
  -- 2. Base LLL or Dm-2HKZ constraints
  have hacc2 : ∀ c ∈ ((match Nat.beq b_prev 2 with
    | true =>
      (fastRange' 0 (s - 1)).foldl (fun (acc : List PolyConstraint) i =>
        { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: acc) acc1
    | false =>
      let U := gsIterUQ24 s b_prev T_inner
      let cSplit : PolyConstraint := {
        posPoly := (s - m_split) * prefSumLit m_split,
        negPoly := m_split * (prefSumLit s - prefSumLit m_split),
        rhsPos  := s * U.getD m_split 0, rhsNeg := 0
      }
      let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
        (fastRange' a0 (b0 - 1 - a0)).foldl (fun (acc : List PolyConstraint) i =>
          let Lmax := b0 - i
          let pi := pow64Lit i
          let pi1 := pow64Lit (i + 1)
          let pfi1 := prefSumLit (i + 1)
          let accL : List PolyConstraint := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun (a : List PolyConstraint) k =>
            { posPoly := (k - 1) * pi,
              negPoly := prefSumLit (i + k) - pfi1,
              rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc0
      let aH1 := addHalf (cSplit :: acc1) 0 m_split
      let aH2 := addHalf aH1 m_split s
      { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split, rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2) : List PolyConstraint), hP c := by
    by_cases hbp : b_prev = 2
    · have hbeq : Nat.beq b_prev 2 = true := by rw [hbp]; rfl
      rw [hbeq]; dsimp only
      apply hfold_cons _ _ acc1 hacc1
      intro i hi
      have ⟨_, hi2⟩ := mem_fastRange' hi
      exact hpair i LN_LLL_NAT (by omega) (by simpa [LN_LLL_Q24] using hyp.hlll_base hbp i (by omega))
    · have hbeq : Nat.beq b_prev 2 = false := by
        cases h : Nat.beq b_prev 2
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hbp
      rw [hbeq]; dsimp only
      have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
      have hcsplit : hP {
          posPoly := (s - m_split) * prefSumLit m_split,
          negPoly := m_split * (prefSumLit s - prefSumLit m_split),
          rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0 } := by
        have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
          (c2 := m_split) (a2 := m_split) (b2 := s)
          (rhsQ24 := ((s * (gsIterUQ24 s b_prev T_inner).getD m_split 0 : Nat) : Int)) (z := z)
          (by unfold MAX_COEFF_VAL; omega)
          (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U hbp)
        dsimp only [hP, PolyConstraint.rhsInt]
        rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
      have hhalf_ok : ∀ (a0 b0 : Nat) (acc0 : List PolyConstraint),
          b0 ≤ s → (∀ c ∈ acc0, hP c) →
          (∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
            ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
              ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          ∀ c ∈ (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
            let Lmax := b0 - i
            let pi := pow64Lit i
            let pi1 := pow64Lit (i + 1)
            let pfi1 := prefSumLit (i + 1)
            let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
            let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
            ks.foldl (fun a k =>
              { posPoly := (k - 1) * pi,
                negPoly := prefSumLit (i + k) - pfi1,
                rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc0, hP c := by
        intro a0 b0 acc0 hb0 hinit hlov hce
        have hstep_fold : ∀ (ls : List Nat) (acc : List PolyConstraint),
            (∀ c ∈ acc, hP c) → (∀ i ∈ ls, a0 ≤ i ∧ i < b0 - 1) →
            ∀ c ∈ ls.foldl (fun acc i =>
              let Lmax := b0 - i
              let pi := pow64Lit i
              let pi1 := pow64Lit (i + 1)
              let pfi1 := prefSumLit (i + 1)
              let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
              let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
              ks.foldl (fun a k =>
                { posPoly := (k - 1) * pi,
                  negPoly := prefSumLit (i + k) - pfi1,
                  rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc, hP c := by
          intro ls
          induction ls with
          | nil => intro acc ha _; exact ha
          | cons i is ih =>
            intro acc ha his
            simp only [List.foldl_cons]
            apply ih
            · have ⟨hi1, hi2⟩ := his i (List.mem_cons_self ..)
              have haccL : ∀ c ∈ ({ posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc), hP c := by
                intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
                · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hlov i hi1 hi2)
                · exact ha c hc'
              apply hfold_cons _ _ _ haccL
              intro k hk
              have hk_bounds : 2 ≤ k ∧ i + k ≤ b0 := by
                rcases List.mem_append.mp hk with h1 | h2
                · rw [List.mem_filter] at h1
                  have hk2 : 2 ≤ k := by
                    have hmem := h1.1; unfold SPARSE_K at hmem
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
                  have hklt : k < b0 - i := Nat.le_of_ble_eq_true h1.2
                  omega
                · simp only [List.mem_singleton] at h2; omega
              have h1 := polyConstr_of_ranges (s := s) (c1 := k - 1) (a1 := i) (b1 := i + 1)
                (c2 := 1) (a2 := i + 1) (b2 := i + k)
                (rhsQ24 := ((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int)) (z := z)
                (by unfold MAX_COEFF_VAL; omega)
                (by unfold MAX_COEFF_VAL; omega)
                (by omega) (by omega) (by omega) (by omega)
                (by
                  have hrew : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) : ℝ) =
                      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) := by
                    unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
                  rw [hrew]; simpa [ico_succ_self] using hce i hi1 hi2 k hk_bounds.1 hk_bounds.2)
              dsimp only [hP, PolyConstraint.rhsInt]
              rw [hpow i (by omega), pow_eq_range_diff i,
                hpref (i + k) (by omega), hpref (i + 1) (by omega)]
              simpa using h1
            · intro j hj; exact his j (List.mem_cons_of_mem i hj)
        apply hstep_fold _ acc0 hinit
        intro i hi; have ⟨h1, h2⟩ := mem_fastRange' hi; omega
      let cSplitVal : PolyConstraint := {
        posPoly := (s - m_split) * prefSumLit m_split,
        negPoly := m_split * (prefSumLit s - prefSumLit m_split),
        rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0
      }
      have h1_init : ∀ c ∈ (cSplitVal :: acc1), hP c := by
        intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcsplit
        · exact hacc1 c hc'
      have haH1 := hhalf_ok 0 m_split _ (by omega) h1_init
        (fun i _ hi => hyp.hlovasz_lo hbp i hi)
        (fun i _ hi k hk1 hk2 => hyp.hce_lo hbp i hi k hk1 hk2)
      have haH2 := hhalf_ok m_split s _ (le_refl _) haH1
        (fun i hi1 hi2 => hyp.hlovasz_hi hbp i hi1 hi2)
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbp i hi1 hi2 k hk1 hk2)
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · have hbm := hpair (m_split - 1) LN_LLL_NAT (by omega) (by
          rw [Nat.sub_add_cancel hm1]; simpa [LN_LLL_Q24] using hyp.hbdry_lll hbp)
        simpa [Nat.sub_add_cancel hm1] using hbm
      · exact haH2 c hc'
  -- 3. Top vs Inner constraints
  unfold PolyConstrsValid mkDm2HkzPolyConstrs
  dsimp only
  intro c hc
  rw [List.mem_reverse] at hc
  cases htop : isTop with
  | true =>
    rw [htop] at hc; dsimp only at hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
        (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := 0) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
        (by rw [hyp.htop_sum htop]; norm_num)
      dsimp only [PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
          (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := 0) (z := z)
          (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _)
          (by rw [hyp.htop_sum htop]; norm_num)
        dsimp only [PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
      · exact hacc2 c hc2
  | false =>
    rw [htop] at hc; dsimp only at hc
    have hctail : hP ⟨pow64Lit (s - 1), 0, lnGbHiLit s + EPS_TOP_NAT, 0⟩ := by
      have hs2 := hyp.hs_pos
      have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := s - 1) (b1 := s)
        (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := ((lnGbHiLit s + EPS_TOP_NAT : Nat) : Int)) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (by omega) (le_refl _) (le_refl 0) (Nat.zero_le _)
        (by
          have heq : Finset.Ico (s - 1) s = {s - 1} := by
            rw [show s = (s - 1) + 1 by omega]; exact ico_succ_self (s - 1)
          rw [heq, lnGbHiLit_eq hs160]; simpa [EPS_TOP_Q24] using hyp.hinner_tail htop)
      dsimp only [hP, PolyConstraint.rhsInt]
      rw [hpow (s - 1) (by omega), pow_eq_range_diff (s - 1), show (s - 1) + 1 = s by omega]
      simpa using h1
    have hct0 : hP (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)) := by
      have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
        (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := -(s : Int) * t0Q24) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
        (by simpa using hyp.hinner_t0 htop)
      dsimp only [hP]; rw [mkPolyInt_rhsInt]
      have hp0 : (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)).posPoly = 0 := by
        cases (-(s : Int) * t0Q24) <;> rfl
      have hn0 : (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)).negPoly = prefSumLit s := by
        cases (-(s : Int) * t0Q24) <;> rfl
      rw [hp0, hn0, hpref s (le_refl _)]; simpa using h1
    cases ht1 : t1Opt with
    | none =>
      rw [ht1] at hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact hct0
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact hctail
        · exact hacc2 c hc2
    | some t1 =>
      rw [ht1] at hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
          (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := (s : Int) * t1) (z := z)
          (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _)
          (by simpa using hyp.hinner_t1 htop t1 ht1)
        have hp1 : (mkPolyInt (prefSumLit s) 0 ((s : Int) * t1)).posPoly = prefSumLit s := by
          cases ((s : Int) * t1) <;> rfl
        have hn1 : (mkPolyInt (prefSumLit s) 0 ((s : Int) * t1)).negPoly = 0 := by
          cases ((s : Int) * t1) <;> rfl
        rw [mkPolyInt_rhsInt, hp1, hn1, hpref s (le_refl _)]; simpa using h1
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact hct0
        · rcases List.mem_cons.mp hc2 with rfl | hc3
          · exact hctail
          · exact hacc2 c hc3

theorem mkStepFn_valid {s b_prev m_split : Nat} {isTop : Bool}
    {t0Q24 : Int} {t1Opt : Option Int} {T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split isTop t0Q24 t1Opt T_inner z) :
    ∀ i < s - 1, z i - z (i + 1) ≤ (mkStepFn b_prev m_split i : ℝ) / (D24 : ℝ) := by
  intro i hi
  unfold mkStepFn
  by_cases hbp : b_prev = 2
  · have hb : Nat.beq b_prev 2 = true := by rw [hbp]; rfl
    simp only [hb, Bool.true_or]
    simpa [LN_LLL_Q24] using hyp.hlll_base hbp i hi
  · have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
    by_cases him : i = m_split - 1
    · subst him
      have hb : Nat.beq (m_split - 1) (m_split - 1) = true := Nat.beq_refl _
      simp only [hb, Bool.or_true]
      rw [Nat.sub_add_cancel hm1]
      simpa [LN_LLL_Q24] using hyp.hbdry_lll hbp
    · have hb1 : Nat.beq b_prev 2 = false := by
        cases h : Nat.beq b_prev 2
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hbp
      have hb2 : Nat.beq i (m_split - 1) = false := by
        cases h : Nat.beq i (m_split - 1)
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) him
      simp only [hb1, hb2, Bool.or_false]
      by_cases hlt_m : i < m_split - 1
      · simpa [LN_LOVASZ_Q24] using hyp.hlovasz_lo hbp i hlt_m
      · simpa [LN_LOVASZ_Q24] using hyp.hlovasz_hi hbp i (by omega) hi

#print axioms lnGbCENat160Lo_spec
#print axioms lnGbHiLit_eq_all
#print axioms mkDm2HkzPolyConstrs_valid
#print axioms mkStepFn_valid

end HermiteSVP.W6.PolyConstrs
