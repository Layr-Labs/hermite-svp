import Submission.Compressor.Babai.Math

/-!
# Project 3: Babai Compression — Pure Integer `2M-Adapt` Parameter Selection (`InitMath`)

Pure 64-bit integer specification and mathematical proofs for `babaiInitCode`:
- Zero floating point, zero `sqrt`, zero `log₂`, zero 128-bit multiplication.
- Inputs: `D_k = r_k^2 * scale` (`0 < D_k < 2^42`) and `csSq = (c * s)^2 * scale` (`0 < csSq < 2^42`).
- Fixed-point scale `S = 1024`, `eps = 1/16`, `γ = 13/18`, `κ = c/2`:
  - `initSelectCoord D_k csSq` produces `(cp_k, phiFixed_k)` matching the RV64IM loop bit-for-bit,
    including Adaptive Half-Shift (`m = 0, centered = true`) whenever `D_k ≥ 16 * csSq`!
  - `initBudget D csSq = (13 * 512 * d + 9 * ∑ phiFixed_k) / 9216 = ⌊(13/18)*d + (∑ phiFixed_k)/1024⌋`.
- Proves BOTH:
  1. **Deterministic Euclidean-Ball Non-Overflow** (`initParams_nonoverflow_and_bound`),
  2. **Sharp `heuristic-remover` Slot-Size Formula (ZERO `+1` Slack):**
     `(st.B : ℝ) ≤ log₂(s^d / ∏ r_k) + ∑ max(0, log₂(r_k / ((c/2)*s))) + (log₂ c + 379/126) * d`
     (using exact rational certificate `((9/26) * (32/31)^2)^16 ≤ 1/2^23`!).
-/

namespace Compressor.Babai

open Finset

-- =====================================================================
-- Section 1: Pure Integer Parameter Selector (`initSelectCoord`, `initBudget`)
-- =====================================================================

/-- Integer shift-search loop: finds smallest `m ≥ 1` such that
`13 * D_k * (2^(m+3) - 1)^2 ≥ 576 * csSq` (equivalently `beta(m) ≥ 1/8` at `eps = 1/16`, `γ = 13/18`).
Returns `(m, num, prevNum)`. With `fuel = 25`, always terminates for `0 < D_k < csSq < 2^42`. -/
def initSearchLoop (D_k csSq : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, m, _, prevNum => (m, 0, prevNum)
  | fuel + 1, m, p, prevNum =>
    let t := p - 1
    let num := 13 * D_k * t * t
    if 576 * csSq ≤ num then (m, num, prevNum)
    else initSearchLoop D_k csSq fuel (m + 1) (2 * p) num

/-- Pure 64-bit integer `2M-Adapt` coordinate selector matching `babaiInitCode` bit-for-bit.
Returns `(cp, phiFixed)` where `phiFixed / 1024 ≥ coordPhi cp r_k ((13/18)/(c*s)^2) (1/16)`. -/
def initSelectCoord (D_k csSq : Nat) : RiceCoordParam × Nat :=
  if 16 * csSq ≤ D_k then
    (⟨0, .unary, true⟩, 1024)
  else if csSq ≤ D_k then
    (⟨1, .shifted3, false⟩, 3072)
  else
    let (m, num, prevNum) := initSearchLoop D_k csSq 25 1 16 0
    if m = 1 then
      (⟨1, .shifted3, false⟩, 3072)
    else if num ≤ 1152 * csSq then
      (⟨m, .shifted3, false⟩, (m + 2) * 1024)
    else if num < 1536 * csSq then
      (⟨m, .unary, false⟩, (m + 1) * 1024 + (1179648 * csSq + num - 1) / num)
    else if num ≤ 2304 * csSq then
      (⟨m, .unary, false⟩, (m + 2) * 1024 - (2 * num) / (9 * csSq))
    else
      (⟨m - 1, .shifted3, false⟩, (m - 1) * 1024 + (1179648 * csSq + prevNum - 1) / prevNum)

/-- Sum of scaled Lagrangian excesses `∑_k phiFixed_k` (at scale `S = 1024`). -/
def initPhiSum {d : Nat} (D : Fin d → Nat) (csSq : Nat) : Nat :=
  ∑ k : Fin d, (initSelectCoord (D k) csSq).2

/-- Exact `Nat.floor` integer bit-budget `B = ⌊(13/18) * d + (∑ phiFixed_k) / 1024⌋`. -/
def initBudget {d : Nat} (D : Fin d → Nat) (csSq : Nat) : Nat :=
  (13 * 512 * d + 9 * initPhiSum D csSq) / 9216

/-- Bundled `Babai2MParams d` produced by `babaiInitCode`. -/
def initParams {d : Nat} (M : Fin d → Fin d → Int) (D : Fin d → Nat) (csSq : Nat) :
    Babai2MParams d :=
  ⟨M, 63, initBudget D csSq, fun k => (initSelectCoord (D k) csSq).1, by decide⟩

-- =====================================================================
-- Section 2: Termination, Bounds & Exact Formula of `initSearchLoop`
-- =====================================================================

private theorem ratio_step_bound {D_k m : Nat} (hm : 2 ≤ m) :
    225 * (13 * D_k * (2 ^ (m + 3) - 1) * (2 ^ (m + 3) - 1)) ≤
      961 * (13 * D_k * (2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1)) := by
  set t := 2 ^ (m + 3) - 1
  set t_prev := 2 ^ (m + 2) - 1
  have htp_ge : 15 ≤ t_prev := by
    have : 2 ^ 4 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ht_le : 15 * t ≤ 31 * t_prev := by
    have hpow : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by rw [pow_succ]; ring
    omega
  have hsq : 225 * (t * t) ≤ 961 * (t_prev * t_prev) := by nlinarith
  have h1 : 225 * (13 * D_k * t * t) = 13 * D_k * (225 * (t * t)) := by ring
  have h2 : 961 * (13 * D_k * t_prev * t_prev) = 13 * D_k * (961 * (t_prev * t_prev)) := by ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left (13 * D_k) hsq

private theorem m_ge22_impossible {D_k csSq m prevNum : Nat}
    (hD0 : 0 < D_k) (hcs_lt : csSq < 2 ^ 42) (hm : 22 ≤ m)
    (hp_eq : prevNum = 13 * D_k * (2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1))
    (hp_lt : prevNum < 576 * csSq) : False := by
  have hpow : 2 ^ 24 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have htp : 2 ^ 24 - 1 ≤ 2 ^ (m + 2) - 1 := by omega
  have hsq : (2 ^ 24 - 1) * (2 ^ 24 - 1) ≤ (2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1) :=
    Nat.mul_le_mul htp htp
  have hbig : 576 * 2 ^ 42 ≤ 13 * (2 ^ 24 - 1) * (2 ^ 24 - 1) := by decide
  have hge : 13 * (2 ^ 24 - 1) * (2 ^ 24 - 1) ≤ prevNum := by
    rw [hp_eq]
    have : 13 * 1 * ((2 ^ 24 - 1) * (2 ^ 24 - 1)) ≤
        13 * D_k * ((2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 13 hD0) hsq
    nlinarith
  omega

private theorem initSearchLoop_spec {D_k csSq : Nat}
    (hD0 : 0 < D_k) (hD_lt : D_k < csSq) (hcs_lt : csSq < 2 ^ 42) :
    ∀ (fuel m prevNum : Nat),
      1 ≤ m → m + fuel = 26 →
      (m ≥ 2 → prevNum = 13 * D_k * (2 ^ (m + 2) - 1) * (2 ^ (m + 2) - 1) ∧ prevNum < 576 * csSq) →
      let res := initSearchLoop D_k csSq fuel m (2 ^ (m + 3)) prevNum
      m ≤ res.1 ∧ res.1 ≤ 21 ∧
      res.2.1 = 13 * D_k * (2 ^ (res.1 + 3) - 1) * (2 ^ (res.1 + 3) - 1) ∧
      576 * csSq ≤ res.2.1 ∧
      res.2.1 < 2925 * csSq ∧
      (res.1 ≥ 2 →
        res.2.2 = 13 * D_k * (2 ^ (res.1 + 2) - 1) * (2 ^ (res.1 + 2) - 1) ∧
        res.2.2 < 576 * csSq ∧ 0 < res.2.2) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m prevNum _ hsum hprev
    obtain ⟨hp_eq, hp_lt⟩ := hprev (by omega)
    exact False.elim (m_ge22_impossible hD0 hcs_lt (by omega) hp_eq hp_lt)
  | succ f ih =>
    intro m prevNum hm1 hsum hprev
    unfold initSearchLoop
    dsimp only
    set t := 2 ^ (m + 3) - 1
    set num := 13 * D_k * t * t
    have hnum_upper : num < 2925 * csSq := by
      by_cases hm_eq : m = 1
      · subst hm_eq
        have ht : t = 15 := rfl
        have hcalc : num = 2925 * D_k := by dsimp only [num]; rw [ht]; ring
        omega
      · obtain ⟨hp_eq, hp_lt⟩ := hprev (by omega)
        have hmul := ratio_step_bound (D_k := D_k) (m := m) (by omega)
        rw [← hp_eq] at hmul
        change 225 * num ≤ 961 * prevNum at hmul
        nlinarith
    by_cases hstop : 576 * csSq ≤ num
    · simp only [hstop, ↓reduceIte]
      have hm_le21 : m ≤ 21 := by
        by_contra hgt
        obtain ⟨hp_eq, hp_lt⟩ := hprev (by omega)
        exact m_ge22_impossible hD0 hcs_lt (by omega) hp_eq hp_lt
      refine ⟨le_rfl, hm_le21, rfl, trivial, hnum_upper, ?_⟩
      intro hm2
      obtain ⟨hp_eq, hp_lt⟩ := hprev hm2
      have htp_pos : 0 < 2 ^ (m + 2) - 1 := by
        have : 2 ^ 4 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      refine ⟨hp_eq, hp_lt, ?_⟩
      rw [hp_eq]; positivity
    · simp only [hstop, ↓reduceIte]
      have h2p : 2 * 2 ^ (m + 3) = 2 ^ (m + 1 + 3) := by
        rw [show m + 1 + 3 = m + 3 + 1 by omega, pow_succ]; ring
      rw [h2p]
      have hrec := ih (m + 1) num (by omega) (by omega) (fun _ =>
        ⟨by simp only [show m + 1 + 2 = m + 3 by omega]; rfl, Nat.lt_of_not_ge hstop⟩)
      exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩

theorem initSearchLoop_valid {D_k csSq : Nat}
    (hD0 : 0 < D_k) (hD_lt : D_k < csSq) (hcs_lt : csSq < 2 ^ 42) :
    let res := initSearchLoop D_k csSq 25 1 16 0
    1 ≤ res.1 ∧ res.1 ≤ 21 ∧
    res.2.1 = 13 * D_k * (2 ^ (res.1 + 3) - 1) * (2 ^ (res.1 + 3) - 1) ∧
    576 * csSq ≤ res.2.1 ∧
    res.2.1 < 2925 * csSq ∧
    (res.1 ≥ 2 →
      res.2.2 = 13 * D_k * (2 ^ (res.1 + 2) - 1) * (2 ^ (res.1 + 2) - 1) ∧
      res.2.2 < 576 * csSq ∧ 0 < res.2.2) :=
  initSearchLoop_spec hD0 hD_lt hcs_lt 25 1 0 le_rfl rfl (fun h => absurd h (by omega))

theorem initSelectCoord_shift_le {D_k csSq : Nat}
    (hD0 : 0 < D_k) (_hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42) :
    (initSelectCoord D_k csSq).1.shift ≤ 21 ∧
    ((initSelectCoord D_k csSq).1.shift = 0 →
      (initSelectCoord D_k csSq).1.mode = .unary ∧ (initSelectCoord D_k csSq).1.centered = true) ∧
    (initSelectCoord D_k csSq).2 ≤ 24576 := by
  unfold initSelectCoord
  split_ifs with h16 h1
  · exact ⟨by decide, fun _ => ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨by decide, fun h => absurd h (by decide), by decide⟩
  · have hs := initSearchLoop_valid hD0 (Nat.lt_of_not_ge h1) hcs_lt
    rcases hres : initSearchLoop D_k csSq 25 1 16 0 with ⟨m, num, prevNum⟩
    rw [hres] at hs
    dsimp only at hs ⊢
    rcases hs with ⟨hm1, hm21, hnum_eq, hnum_ge, hnum_lt, hprev⟩
    split_ifs with hm_eq h1152 h1536 h2304
    · exact ⟨by decide, fun h => absurd h (by decide), by decide⟩
    · refine ⟨by dsimp only; omega, fun h => by dsimp only at h; omega, by
        dsimp only; have := Nat.zero_le ((2 * num) / (9 * csSq)); omega⟩
    · have hnum_pos : 0 < num := by omega
      have hdiv_le : (1179648 * csSq + num - 1) / num ≤ 1024 := by
        rw [Nat.div_le_iff_le_mul_add_pred hnum_pos]
        have : 1179648 * csSq ≤ 1024 * num := by nlinarith [Nat.lt_of_not_ge h1152]
        omega
      refine ⟨by dsimp only; omega, fun h => by dsimp only at h; omega, by dsimp only; omega⟩
    · refine ⟨by dsimp only; omega, fun h => by dsimp only at h; omega, by
        dsimp only; have := Nat.zero_le ((2 * num) / (9 * csSq)); omega⟩
    · obtain ⟨hp_eq, hp_lt, hp_pos⟩ := hprev (by omega)
      have hmul := ratio_step_bound (D_k := D_k) (m := m) (by omega)
      rw [← hnum_eq, ← hp_eq] at hmul
      have hp_ge : 512 * csSq ≤ prevNum := by nlinarith [Nat.lt_of_not_ge h2304]
      have hdiv_le : (1179648 * csSq + prevNum - 1) / prevNum ≤ 2305 := by
        rw [Nat.div_le_iff_le_mul_add_pred hp_pos]
        have : 1179648 * csSq ≤ 2305 * prevNum := by nlinarith
        omega
      refine ⟨by dsimp only; omega, fun h => by dsimp only at h; omega, by dsimp only; omega⟩

-- =====================================================================
-- Section 3: Exact Real-Valued `coordPhi` Soundness & Tightness
-- =====================================================================

private theorem beta_eq_num_div {D_k csSq m : Nat} {r_k s c : ℝ}
    (hcs0 : 0 < csSq) (_hs : 0 < s) (_hc : 0 < c) (hm : 1 ≤ m)
    (hratio : (D_k : ℝ) / (csSq : ℝ) = r_k ^ 2 / (c * s) ^ 2) :
    ((13 / 18 : ℝ) / (c * s) ^ 2) * (r_k * ((2 : ℝ) ^ (m - 1) - 1 / 16)) ^ 2 =
      ((13 * D_k * (2 ^ (m + 3) - 1) * (2 ^ (m + 3) - 1) : Nat) : ℝ) / (4608 * (csSq : ℝ)) := by
  have hcs_r : (csSq : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_ge : 1 ≤ 2 ^ (m + 3) := Nat.one_le_two_pow
  have hpow_split : (2 : ℝ) ^ (m + 3) = 16 * (2 : ℝ) ^ (m - 1) := by
    have : m + 3 = (m - 1) + 4 := by omega
    rw [this, pow_add]; norm_num; ring
  have hsub : ((2 ^ (m + 3) - 1 : Nat) : ℝ) = 16 * ((2 : ℝ) ^ (m - 1) - 1 / 16) := by
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow_split]
    ring
  push_cast
  rw [hsub]
  have hr2 : r_k ^ 2 / (c * s) ^ 2 = (D_k : ℝ) / (csSq : ℝ) := hratio.symm
  calc ((13 / 18 : ℝ) / (c * s) ^ 2) * (r_k * ((2 : ℝ) ^ (m - 1) - 1 / 16)) ^ 2
      = (13 / 18 : ℝ) * (r_k ^ 2 / (c * s) ^ 2) * ((2 : ℝ) ^ (m - 1) - 1 / 16) ^ 2 := by ring
    _ = (13 / 18 : ℝ) * ((D_k : ℝ) / (csSq : ℝ)) * ((2 : ℝ) ^ (m - 1) - 1 / 16) ^ 2 := by rw [hr2]
    _ = 13 * (D_k : ℝ) * (16 * ((2 : ℝ) ^ (m - 1) - 1 / 16)) *
          (16 * ((2 : ℝ) ^ (m - 1) - 1 / 16)) / (4608 * (csSq : ℝ)) := by
          field_simp [hcs_r]; ring

private theorem ceil_div_bounds {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : Nat) : ℝ) ∧
    (((a + b - 1) / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) + 1 := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · rw [div_le_iff₀ hb_r]
    have hnat : a ≤ ((a + b - 1) / b) * b := by
      have h := Nat.div_add_mod (a + b - 1) b
      have hmod := Nat.mod_lt (a + b - 1) hb
      rw [Nat.mul_comm] at h
      omega
    exact_mod_cast hnat
  · have hnat : ((a + b - 1) / b) * b ≤ a + b := by
      have h := Nat.div_mul_le_self (a + b - 1) b
      omega
    have hreal : (((a + b - 1) / b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hnat
    have hdiv : (a : ℝ) / (b : ℝ) + 1 = ((a : ℝ) + (b : ℝ)) / (b : ℝ) := by
      field_simp [ne_of_gt hb_r]
    rw [hdiv, le_div_iff₀ hb_r]
    exact hreal

private theorem floor_div_bounds {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : Nat) : ℝ) ∧
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  constructor
  · have hnat : a ≤ (a / b) * b + b := by
      have h := Nat.div_add_mod a b
      have hmod := Nat.mod_lt a hb
      nlinarith
    have hreal : (a : ℝ) ≤ ((a / b : Nat) : ℝ) * (b : ℝ) + (b : ℝ) := by exact_mod_cast hnat
    have hdiv : (a : ℝ) / (b : ℝ) - 1 = ((a : ℝ) - (b : ℝ)) / (b : ℝ) := by
      field_simp [ne_of_gt hb_r]
    rw [hdiv, div_le_iff₀ hb_r]
    linarith
  · rw [le_div_iff₀ hb_r]
    exact_mod_cast Nat.div_mul_le_self a b

/-- **Pointwise Exactness of `initSelectCoord`:**
`coordPhi cp r_k lam (1/16) ≤ phiFixed / 1024 ≤ coordPhi cp r_k lam (1/16) + 1/1024`! -/
theorem initSelectCoord_phi_sandwich {D_k csSq : Nat} {r_k s c : ℝ}
    (hD0 : 0 < D_k) (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hs : 0 < s) (hc : 0 < c)
    (hratio : (D_k : ℝ) / (csSq : ℝ) = r_k ^ 2 / (c * s) ^ 2) :
    let res := initSelectCoord D_k csSq
    let lam : ℝ := (13 / 18 : ℝ) / (c * s) ^ 2
    coordPhi res.1 r_k lam (1 / 16) ≤ (res.2 : ℝ) / 1024 ∧
    (res.2 : ℝ) / 1024 ≤ coordPhi res.1 r_k lam (1 / 16) + 1 / 1024 := by
  set lam : ℝ := (13 / 18 : ℝ) / (c * s) ^ 2
  have hcs_r : (0 : ℝ) < (csSq : ℝ) := Nat.cast_pos.mpr hcs0
  unfold initSelectCoord
  split_ifs with h16 h1
  · dsimp only [coordPhi, phiM0Centered]
    have ha_ge : (104 / 9 : ℝ) ≤ lam * r_k ^ 2 := by
      have h16_r : 16 * (csSq : ℝ) ≤ (D_k : ℝ) := by exact_mod_cast h16
      have hdiv : (16 : ℝ) ≤ r_k ^ 2 / (c * s) ^ 2 := by
        rw [← hratio, le_div_iff₀ hcs_r]; linarith
      have hmul : lam * r_k ^ 2 = (13 / 18 : ℝ) * (r_k ^ 2 / (c * s) ^ 2) := by
        dsimp only [lam]; ring
      rw [hmul]; linarith
    have hav : (1 : ℝ) ≤ lam * r_k ^ 2 * (1 / 2 - 1 / 16) := by nlinarith
    have hmax1 : max (1 : ℝ) (3 - lam * r_k ^ 2 * (1 / 2 - 1 / 16) ^ 2) = 1 :=
      max_eq_left (by nlinarith)
    simp only [↓reduceIte, hav, hmax1]
    constructor <;> norm_num
  · dsimp only [coordPhi, phiS3Floor]
    have hb1 : (1 / 8 : ℝ) ≤ lam * (r_k * ((2 : ℝ) ^ (1 - 1) - 1 / 16)) ^ 2 := by
      rw [beta_eq_num_div hcs0 hs hc le_rfl hratio, le_div_iff₀ (by positivity)]
      have h1_r : (csSq : ℝ) ≤ (D_k : ℝ) := by exact_mod_cast h1
      have h15 : ((13 * D_k * (2 ^ (1 + 3) - 1) * (2 ^ (1 + 3) - 1) : Nat) : ℝ) = 2925 * (D_k : ℝ) := by
        have : 13 * D_k * (2 ^ (1 + 3) - 1) * (2 ^ (1 + 3) - 1) = 2925 * D_k := by ring
        rw [this]; push_cast; rfl
      rw [h15]; linarith
    simp only [one_ne_zero, ↓reduceIte, hb1]
    constructor <;> norm_num
  · have hD_lt : D_k < csSq := Nat.lt_of_not_ge h1
    have hs_val := initSearchLoop_valid hD0 hD_lt hcs_lt
    rcases hres : initSearchLoop D_k csSq 25 1 16 0 with ⟨m, num, prevNum⟩
    rw [hres] at hs_val
    dsimp only at hs_val ⊢
    rcases hs_val with ⟨hm1, hm21, hnum_eq, hnum_ge, hnum_lt, hprev⟩
    have hbeta_m : lam * (r_k * ((2 : ℝ) ^ (m - 1) - 1 / 16)) ^ 2 =
        (num : ℝ) / (4608 * (csSq : ℝ)) := by
      rw [beta_eq_num_div hcs0 hs hc hm1 hratio, hnum_eq]
    have hbm_ge18 : (1 / 8 : ℝ) ≤ (num : ℝ) / (4608 * (csSq : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (576 * csSq : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum_ge
      linarith
    have hnum_pos : 0 < num := by omega
    split_ifs with hm_eq h1152 h1536 h2304
    · dsimp only [coordPhi, phiS3Floor]
      subst hm_eq
      simp only [one_ne_zero, ↓reduceIte, hbeta_m, hbm_ge18]
      constructor <;> norm_num
    · dsimp only [coordPhi, phiS3Floor]
      have hne0 : m ≠ 0 := by omega
      simp only [hne0, ↓reduceIte, hbeta_m, hbm_ge18]
      push_cast; constructor <;> linarith
    · dsimp only [coordPhi, phiUnaryFloor]
      have hne0 : m ≠ 0 := by omega
      have hnot1 : ¬(1 ≤ (num : ℝ) / (4608 * (csSq : ℝ))) := by
        rw [not_le, div_lt_iff₀ (by positivity)]
        have : (num : ℝ) < 1536 * (csSq : ℝ) := by exact_mod_cast h1536
        linarith
      have hnot13 : ¬((1 / 3 : ℝ) ≤ (num : ℝ) / (4608 * (csSq : ℝ))) := by
        rw [not_le, div_lt_iff₀ (by positivity)]
        have : (num : ℝ) < 1536 * (csSq : ℝ) := by exact_mod_cast h1536
        linarith
      simp only [hne0, ↓reduceIte, hbeta_m, hnot1, hnot13]
      obtain ⟨hlo, hhi⟩ := ceil_div_bounds (a := 1179648 * csSq) (b := num) hnum_pos
      have hinv_eq : 1 / (4 * ((num : ℝ) / (4608 * (csSq : ℝ)))) =
          ((1179648 * csSq : Nat) : ℝ) / (num : ℝ) / 1024 := by
        push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hnum_pos), ne_of_gt hcs_r]; ring
      have hdiv_add : (((m + 1) * 1024 + (1179648 * csSq + num - 1) / num : Nat) : ℝ) / 1024 =
          (m : ℝ) + 1 + (((1179648 * csSq + num - 1) / num : Nat) : ℝ) / 1024 := by
        push_cast; ring
      rw [hinv_eq, hdiv_add]
      constructor <;> linarith
    · dsimp only [coordPhi, phiUnaryFloor]
      have hne0 : m ≠ 0 := by omega
      have hnot1 : ¬(1 ≤ (num : ℝ) / (4608 * (csSq : ℝ))) := by
        rw [not_le, div_lt_iff₀ (by positivity)]
        have : (num : ℝ) ≤ 2304 * (csSq : ℝ) := by exact_mod_cast h2304
        linarith
      have hge13 : (1 / 3 : ℝ) ≤ (num : ℝ) / (4608 * (csSq : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 1536 * (csSq : ℝ) ≤ (num : ℝ) := by exact_mod_cast Nat.le_of_not_lt h1536
        linarith
      simp only [hne0, ↓reduceIte, hbeta_m, hnot1, hge13]
      obtain ⟨hlo, hhi⟩ := floor_div_bounds (a := 2 * num) (b := 9 * csSq) (by omega)
      have hq_le : (2 * num) / (9 * csSq) ≤ (m + 2) * 1024 := by
        have : (2 * num) / (9 * csSq) ≤ 512 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; nlinarith
        omega
      have hsub_r : (((m + 2) * 1024 - (2 * num) / (9 * csSq) : Nat) : ℝ) / 1024 =
          (m : ℝ) + 2 - (((2 * num) / (9 * csSq) : Nat) : ℝ) / 1024 := by
        rw [Nat.cast_sub hq_le]; push_cast; ring
      have hbeq : (num : ℝ) / (4608 * (csSq : ℝ)) =
          ((2 * num : Nat) : ℝ) / ((9 * csSq : Nat) : ℝ) / 1024 := by
        push_cast; field_simp [ne_of_gt hcs_r]; ring
      rw [hsub_r, hbeq]
      constructor <;> linarith
    · obtain ⟨hp_eq, hp_lt, hp_pos⟩ := hprev (by omega)
      dsimp only [coordPhi, phiS3Floor]
      have hne0 : m - 1 ≠ 0 := by omega
      have hbeta_prev : lam * (r_k * ((2 : ℝ) ^ (m - 1 - 1) - 1 / 16)) ^ 2 =
          (prevNum : ℝ) / (4608 * (csSq : ℝ)) := by
        rw [beta_eq_num_div hcs0 hs hc (by omega) hratio,
            show m - 1 + 3 = m + 2 by omega, hp_eq]
      have hnot18 : ¬((1 / 8 : ℝ) ≤ (prevNum : ℝ) / (4608 * (csSq : ℝ))) := by
        rw [not_le, div_lt_iff₀ (by positivity)]
        have : (prevNum : ℝ) < 576 * (csSq : ℝ) := by exact_mod_cast hp_lt
        linarith
      simp only [hne0, ↓reduceIte, hbeta_prev, hnot18]
      obtain ⟨hlo, hhi⟩ := ceil_div_bounds (a := 1179648 * csSq) (b := prevNum) hp_pos
      have hinv_eq : 1 / (4 * ((prevNum : ℝ) / (4608 * (csSq : ℝ)))) =
          ((1179648 * csSq : Nat) : ℝ) / (prevNum : ℝ) / 1024 := by
        push_cast; field_simp [ne_of_gt (Nat.cast_pos.mpr hp_pos), ne_of_gt hcs_r]; ring
      have hdiv_add : (((m - 1) * 1024 + (1179648 * csSq + prevNum - 1) / prevNum : Nat) : ℝ) / 1024 =
          ((m - 1 : Nat) : ℝ) + (((1179648 * csSq + prevNum - 1) / prevNum : Nat) : ℝ) / 1024 := by
        push_cast; ring
      rw [hinv_eq, hdiv_add]
      constructor <;> linarith

-- =====================================================================
-- Section 4: Sharp Rational Upper Bound & End-to-End `Init` Guarantees
-- =====================================================================

/-- Exact rational certificate: `twoModeC0 (1/16) + 1/1024 ≤ 379 / 126 < 3.008`
(proven via `((9/26) * (32/31)^2)^16 ≤ 1 / 2^23`!). -/
theorem twoModeC0_add_inv1024_le :
    twoModeC0 (1 / 16 : ℝ) + 1 / 1024 ≤ 379 / 126 := by
  unfold twoModeC0
  have h1 : (1 - (1 / 16 : ℝ) / 2) = 31 / 32 := by norm_num
  rw [h1]
  have hpow16 : ((9 / 26 : ℝ) * (32 / 31 : ℝ) ^ (2 : ℕ)) ^ (16 : ℕ) ≤ (1 / (2 : ℝ) ^ (23 : ℕ)) := by
    norm_num
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow16
  have hlog23 : Real.logb 2 (1 / (2 : ℝ) ^ (23 : ℕ)) = -23 := by
    rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  rw [hlog23, Real.logb_pow, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow] at hlog
  have hinv : Real.logb 2 (32 / 31 : ℝ) = -Real.logb 2 (31 / 32 : ℝ) := by
    rw [← inv_div, Real.logb_inv]
  rw [hinv] at hlog
  push_cast at hlog
  linarith

private theorem twoModeC0_16_rew :
    twoModeC0 (1 / 16 : ℝ) =
      (13 / 18 : ℝ) + 2 - (1 / 2 : ℝ) * Real.logb 2 (13 / 18 : ℝ) - Real.logb 2 (31 / 32 : ℝ) := by
  unfold twoModeC0
  have h926 : (9 / 26 : ℝ) = (1 / 4 : ℝ) / (13 / 18 : ℝ) := by norm_num
  have h31 : (1 - (1 / 16 : ℝ) / 2) = 31 / 32 := by norm_num
  rw [h926, h31, Real.logb_div (by norm_num) (by norm_num)]
  have hq : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  rw [hq]; ring

private theorem twoModeC0_16_ge : (49 / 18 : ℝ) ≤ twoModeC0 (1 / 16 : ℝ) := by
  unfold twoModeC0
  have hlog926 : (-2 : ℝ) ≤ Real.logb 2 (9 / 26 : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 9 / 26)
    have hq : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  have hlog_eps : Real.logb 2 (1 - (1 / 16 : ℝ) / 2) ≤ 0 := by
    simpa [Real.logb_one] using Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
      (by norm_num : (1 - (1 / 16 : ℝ) / 2) ≤ 1)
  linarith

private theorem beta_log_id {m : Nat} {z bm : ℝ} (hm : 1 ≤ m) (hz : 0 < z) (hbm : 0 < bm)
    (heq : bm = (13 / 18 : ℝ) * (z * ((2 : ℝ) ^ (m - 1) - 1 / 16)) ^ 2) :
    (m : ℝ) + Real.logb 2 z =
      1 + (1 / 2 : ℝ) * (Real.logb 2 bm - Real.logb 2 (13 / 18 : ℝ)) -
        Real.logb 2 (1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1)) := by
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (m - 1))
  have hfact_pos : 0 < 1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1) := by
    have : (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1) ≤ 1 / 16 := by
      simpa using div_le_div_of_nonneg_left (by norm_num) zero_lt_one hpow_ge1
    linarith
  have hdiv : bm / (13 / 18 : ℝ) =
      (z * (2 : ℝ) ^ (m - 1) * (1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1))) ^ 2 := by
    rw [heq, mul_div_cancel_left₀ _ (by norm_num : (13 / 18 : ℝ) ≠ 0)]
    have h2ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    congr 1
    field_simp [h2ne]
  rw [← Real.logb_div (ne_of_gt hbm) (by norm_num), hdiv, Real.logb_pow]
  push_cast
  rw [Real.logb_mul (by positivity) (ne_of_gt hfact_pos),
      Real.logb_mul (ne_of_gt hz) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub hm, Nat.cast_one]
  ring

private theorem concave_inv4_le_zero {bm : ℝ} (hlo : (1 / 4 : ℝ) ≤ bm) (hhi : bm ≤ 1 / 3) :
    1 / (4 * bm) + (1 / 2 : ℝ) * Real.logb 2 bm ≤ 0 := by
  have hbm_pos : 0 < bm := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := 1 / bm
  have ht_ge : (3 : ℝ) ≤ t := by dsimp only [t]; rw [le_div_iff₀ hbm_pos]; linarith
  have ht_le : t ≤ 4 := by dsimp only [t]; rw [div_le_iff₀ hbm_pos]; linarith
  set l : ℝ := t - 3
  have hl0 : 0 ≤ l := by dsimp only [l]; linarith
  have hl1 : 0 ≤ 1 - l := by dsimp only [l]; linarith
  have hsum1 : (1 - l) + l = 1 := by ring
  have hcomb : (1 - l) • (3 : ℝ) + l • (4 : ℝ) = t := by simp only [smul_eq_mul, l]; ring
  have hlog_ge : (1 - l) • Real.log 3 + l • Real.log 4 ≤ Real.log t := by
    have h := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 4)) hl1 hl0 hsum1
    rwa [hcomb] at h
  have hlog3 : (3 / 2 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have h89 := Real.log_le_log (by norm_num) (by norm_num : (8 : ℝ) ≤ 9)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      have h : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h, Real.log_pow]; norm_num
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      have h : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h, Real.log_pow]; norm_num
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h, Real.log_pow]; norm_num
  simp only [smul_eq_mul, hlog4] at hlog_ge
  have hlt_ge : (t / 2) * Real.log 2 ≤ Real.log t := by
    have : (1 - l) * ((3 / 2 : ℝ) * Real.log 2) + l * (2 * Real.log 2) = (t / 2) * Real.log 2 := by
      dsimp only [l]; ring
    nlinarith
  have hlb : Real.logb 2 bm = -Real.log t / Real.log 2 := by
    dsimp only [t]; rw [one_div, Real.log_inv, neg_neg]; rfl
  rw [hlb, show 1 / (4 * bm) = t / 4 by dsimp only [t]; ring]
  have hmul : (t / 4 + (1 / 2 : ℝ) * (-Real.log t / Real.log 2)) * (2 * Real.log 2) =
      (t / 2) * Real.log 2 - Real.log t := by field_simp [ne_of_gt hlog2_pos]; ring
  nlinarith

private theorem linear_two_sub_le_one {bm : ℝ} (hpos : 0 < bm) (hhi : bm ≤ 1 / 2) :
    2 - bm + (1 / 2 : ℝ) * Real.logb 2 bm ≤ 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog_2b : Real.log (2 * bm) ≤ 2 * bm - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog_mul : Real.log (2 * bm) = Real.log 2 + Real.log bm :=
    Real.log_mul (by norm_num) (ne_of_gt hpos)
  have hstep : 2 * bm - 1 ≤ Real.log 2 * (2 * bm - 1) := by nlinarith
  unfold Real.logb
  have hmul : (1 / 2 : ℝ) * (Real.log bm / Real.log 2) * (2 * Real.log 2) = Real.log bm := by
    field_simp [ne_of_gt hlog2_pos]
  nlinarith

private theorem opt_overshoot_case {n0 : Nat} {z bp : ℝ}
    (hn0 : 1 ≤ n0) (hz : 0 < z) (hbp_ge : (1 / 9 : ℝ) ≤ bp) (hbp_lt : bp < 1 / 8)
    (hbp_z : bp = (13 / 18 : ℝ) * (z * ((2 : ℝ) ^ (n0 - 1) - 1 / 16)) ^ 2) :
    (13 / 18 : ℝ) + ((n0 : ℝ) + 1 / (4 * bp)) ≤ -Real.logb 2 z + twoModeC0 (1 / 16 : ℝ) := by
  have hbp_pos : 0 < bp := by linarith
  have hid := beta_log_id hn0 hz hbp_pos hbp_z
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n0 - 1) := by
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (n0 - 1))
  have hfact_ge : (15 / 16 : ℝ) ≤ 1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (n0 - 1) := by
    have : (1 / 16 : ℝ) / (2 : ℝ) ^ (n0 - 1) ≤ 1 / 16 := by
      simpa using div_le_div_of_nonneg_left (by norm_num) zero_lt_one hpow_ge1
    linarith
  have hinv_le : 1 / (4 * bp) ≤ 9 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_bp : Real.logb 2 bp ≤ -3 := by
    have h1' := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbp_pos (le_of_lt hbp_lt)
    have h8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  have heps_gap : -Real.logb 2 (1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (n0 - 1)) +
      Real.logb 2 (31 / 32 : ℝ) ≤ 1 / 4 := by
    have h1' := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hfact_ge
    have hpow4 : ((31 / 30 : ℝ) ^ (4 : ℕ)) ≤ 2 := by norm_num
    have hlog4 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow4
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog4
    have hquot : (31 / 32 : ℝ) / (15 / 16 : ℝ) = 31 / 30 := by norm_num
    rw [← hquot, Real.logb_div (by norm_num) (by norm_num)] at hlog4
    linarith
  rw [twoModeC0_16_rew]; linarith

/-- Pointwise optimality bound for `initSelectCoord`. -/
private theorem initSelectCoord_coordPhi_opt {D_k csSq : Nat} {r_k s c : ℝ}
    (hD0 : 0 < D_k) (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hr : 0 < r_k) (hs : 0 < s) (hc : 0 < c)
    (hratio : (D_k : ℝ) / (csSq : ℝ) = r_k ^ 2 / (c * s) ^ 2) :
    (13 / 18 : ℝ) + coordPhi (initSelectCoord D_k csSq).1 r_k ((13 / 18 : ℝ) / (c * s) ^ 2) (1 / 16) ≤
      max 0 (Real.logb 2 ((c / 2) * s / r_k)) + Real.logb 2 2 + twoModeC0 (1 / 16) := by
  set lam : ℝ := (13 / 18 : ℝ) / (c * s) ^ 2
  set z : ℝ := r_k / (c * s)
  have hcs_pos : 0 < c * s := mul_pos hc hs
  have hz_pos : 0 < z := div_pos hr hcs_pos
  have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hsand := initSelectCoord_phi_sandwich hD0 hcs0 hcs_lt hs hc hratio
  have hC0_ge := twoModeC0_16_ge
  have hmax0 : (0 : ℝ) ≤ max 0 (Real.logb 2 ((c / 2) * s / r_k)) := le_max_left _ _
  unfold initSelectCoord at hsand ⊢
  split_ifs with h16 h1
  · simp only [h16, ↓reduceIte] at hsand
    have hphi1 : coordPhi ⟨0, .unary, true⟩ r_k lam (1 / 16) ≤ 1 := by
      have := hsand.1; norm_num at this; exact this
    rw [hlog2_2]; linarith
  · simp only [h16, h1, ↓reduceIte] at hsand
    have hphi3 : coordPhi ⟨1, .shifted3, false⟩ r_k lam (1 / 16) ≤ 3 := by
      have := hsand.1; norm_num at this; exact this
    rw [hlog2_2]; linarith
  · simp only [h16, h1, ↓reduceIte] at hsand
    have hD_lt : D_k < csSq := Nat.lt_of_not_ge h1
    have hlog_ge_negz : -Real.logb 2 z ≤ max 0 (Real.logb 2 ((c / 2) * s / r_k)) + Real.logb 2 2 := by
      have heq : (c / 2) * s / r_k = (2 * z)⁻¹ := by
        dsimp only [z]; field_simp [ne_of_gt hr, ne_of_gt hcs_pos]
      have h1' : Real.logb 2 ((c / 2) * s / r_k) + Real.logb 2 2 = -Real.logb 2 z := by
        rw [heq, Real.logb_inv, Real.logb_mul (by norm_num) (ne_of_gt hz_pos), hlog2_2]; ring
      linarith [le_max_right (0 : ℝ) (Real.logb 2 ((c / 2) * s / r_k))]
    have hs_val := initSearchLoop_valid hD0 hD_lt hcs_lt
    rcases hres : initSearchLoop D_k csSq 25 1 16 0 with ⟨m, num, prevNum⟩
    rw [hres] at hs_val hsand
    dsimp only at hs_val hsand ⊢
    rcases hs_val with ⟨hm1, hm21, hnum_eq, hnum_ge, hnum_lt, hprev⟩
    set bm : ℝ := (num : ℝ) / (4608 * (csSq : ℝ))
    have hbeta_m : lam * (r_k * ((2 : ℝ) ^ (m - 1) - 1 / 16)) ^ 2 = bm := by
      rw [beta_eq_num_div hcs0 hs hc hm1 hratio, ← hnum_eq]
    have hbm_ge18 : (1 / 8 : ℝ) ≤ bm := by
      dsimp only [bm]; rw [le_div_iff₀ (by positivity)]
      have : (576 * csSq : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum_ge
      linarith
    have hbm_pos : 0 < bm := by linarith
    have hbm_z : bm = (13 / 18 : ℝ) * (z * ((2 : ℝ) ^ (m - 1) - 1 / 16)) ^ 2 := by
      rw [← hbeta_m]; dsimp only [lam, z]; field_simp [ne_of_gt hcs_pos]
    split_ifs with hm_eq h1152 h1536 h2304
    · simp only [hm_eq, ↓reduceIte] at hsand
      have hphi3 : coordPhi ⟨1, .shifted3, false⟩ r_k lam (1 / 16) ≤ 3 := by
        have := hsand.1; norm_num at this; exact this
      rw [hlog2_2]; linarith
    · have hid := beta_log_id hm1 hz_pos hbm_pos hbm_z
      have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (m - 1))
      have hlog_f : Real.logb 2 (31 / 32 : ℝ) ≤ Real.logb 2 (1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1)) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) hpow_ge2
          linarith)
      have hlog_bm : Real.logb 2 bm ≤ -2 := by
        have hbm_le14 : bm ≤ 1 / 4 := by
          dsimp only [bm]; rw [div_le_iff₀ (by positivity)]
          have : (num : ℝ) ≤ 1152 * (csSq : ℝ) := by exact_mod_cast h1152
          linarith
        have h1' := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbm_pos hbm_le14
        have hq : Real.logb 2 (1 / 4 : ℝ) = -2 := by
          have : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
          rw [this, Real.logb_inv, Real.logb_pow, hlog2_2]; ring
        linarith
      have hphi_eq : coordPhi ⟨m, .shifted3, false⟩ r_k lam (1 / 16) = (m : ℝ) + 2 := by
        dsimp only [coordPhi, phiS3Floor]; simp only [show m ≠ 0 by omega, ↓reduceIte, hbeta_m, hbm_ge18]
      rw [hphi_eq, twoModeC0_16_rew]; linarith
    · have hid := beta_log_id hm1 hz_pos hbm_pos hbm_z
      have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (m - 1))
      have hlog_f : Real.logb 2 (31 / 32 : ℝ) ≤ Real.logb 2 (1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1)) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) hpow_ge2
          linarith)
      have hbm_ge14 : (1 / 4 : ℝ) ≤ bm := by
        dsimp only [bm]; rw [le_div_iff₀ (by positivity)]
        have : 1152 * (csSq : ℝ) ≤ (num : ℝ) := by exact_mod_cast Nat.le_of_not_ge h1152
        linarith
      have hbm_lt13 : bm < 1 / 3 := by
        dsimp only [bm]; rw [div_lt_iff₀ (by positivity)]
        have : (num : ℝ) < 1536 * (csSq : ℝ) := by exact_mod_cast h1536
        linarith
      have hconc := concave_inv4_le_zero hbm_ge14 (le_of_lt hbm_lt13)
      have hphi_eq : coordPhi ⟨m, .unary, false⟩ r_k lam (1 / 16) = (m : ℝ) + (1 + 1 / (4 * bm)) := by
        dsimp only [coordPhi, phiUnaryFloor]
        simp only [show m ≠ 0 by omega, ↓reduceIte, hbeta_m, show ¬(1 ≤ bm) by linarith,
          show ¬((1 / 3 : ℝ) ≤ bm) by linarith]
      rw [hphi_eq, twoModeC0_16_rew]; linarith
    · have hid := beta_log_id hm1 hz_pos hbm_pos hbm_z
      have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (m - 1))
      have hlog_f : Real.logb 2 (31 / 32 : ℝ) ≤ Real.logb 2 (1 - (1 / 16 : ℝ) / (2 : ℝ) ^ (m - 1)) :=
        Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by
          have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) hpow_ge2
          linarith)
      have hbm_ge13 : (1 / 3 : ℝ) ≤ bm := by
        dsimp only [bm]; rw [le_div_iff₀ (by positivity)]
        have : 1536 * (csSq : ℝ) ≤ (num : ℝ) := by exact_mod_cast Nat.le_of_not_lt h1536
        linarith
      have hbm_le12 : bm ≤ 1 / 2 := by
        dsimp only [bm]; rw [div_le_iff₀ (by positivity)]
        have : (num : ℝ) ≤ 2304 * (csSq : ℝ) := by exact_mod_cast h2304
        linarith
      have hlin := linear_two_sub_le_one hbm_pos hbm_le12
      have hphi_eq : coordPhi ⟨m, .unary, false⟩ r_k lam (1 / 16) = (m : ℝ) + (2 - bm) := by
        dsimp only [coordPhi, phiUnaryFloor]
        simp only [show m ≠ 0 by omega, ↓reduceIte, hbeta_m, show ¬(1 ≤ bm) by linarith, hbm_ge13]
      rw [hphi_eq, twoModeC0_16_rew]; linarith
    · obtain ⟨hp_eq, hp_lt, _⟩ := hprev (by omega)
      set bp : ℝ := (prevNum : ℝ) / (4608 * (csSq : ℝ))
      have hbp_eq : lam * (r_k * ((2 : ℝ) ^ (m - 1 - 1) - 1 / 16)) ^ 2 = bp := by
        rw [beta_eq_num_div hcs0 hs hc (by omega) hratio, show m - 1 + 3 = m + 2 by omega, ← hp_eq]
      have hbp_z : bp = (13 / 18 : ℝ) * (z * ((2 : ℝ) ^ (m - 1 - 1) - 1 / 16)) ^ 2 := by
        rw [← hbp_eq]; dsimp only [lam, z]; field_simp [ne_of_gt hcs_pos]
      have hbp_lt : bp < 1 / 8 := by
        dsimp only [bp]; rw [div_lt_iff₀ (by positivity)]
        have : (prevNum : ℝ) < 576 * (csSq : ℝ) := by exact_mod_cast hp_lt
        linarith
      have hbp_ge : (1 / 9 : ℝ) ≤ bp := by
        have hmul := ratio_step_bound (D_k := D_k) (m := m) (by omega)
        rw [← hnum_eq, ← hp_eq] at hmul
        have hnat : 512 * csSq ≤ prevNum := by nlinarith [Nat.lt_of_not_ge h2304]
        dsimp only [bp]; rw [le_div_iff₀ (by positivity)]
        have : 512 * (csSq : ℝ) ≤ (prevNum : ℝ) := by exact_mod_cast hnat
        linarith
      have hphi_eq : coordPhi ⟨m - 1, .shifted3, false⟩ r_k lam (1 / 16) =
          ((m - 1 : Nat) : ℝ) + 1 / (4 * bp) := by
        dsimp only [coordPhi, phiS3Floor]
        simp only [show m - 1 ≠ 0 by omega, ↓reduceIte, hbp_eq, show ¬((1 / 8 : ℝ) ≤ bp) by linarith]
      have hov := opt_overshoot_case (n0 := m - 1) (by omega) hz_pos hbp_ge hbp_lt hbp_z
      rw [hphi_eq]; linarith

/-- **Master Pure-Math Theorem for `babaiInitCode`:**
For ANY basis profile `(r, mu)` with integer squared norms `D k` and `(c*s)^2`-scaled `csSq`
(`0 < D k < 2^42`, `0 < csSq < 2^42`, `(D k : ℝ) / csSq = (r k)^2 / (c * s)^2`), the pure
64-bit integer `initParams M D csSq` simultaneously satisfies:
1. `∀ k, (st.ps k).shift ≤ 21` and `st.B ≤ 25 * d` (hence `< 2^58` for `d < 2^20`),
2. **Exact `heuristic-remover` Slot-Size Formula (ZERO `+1` Slack!):**
   `(st.B : ℝ) ≤ log₂(s^d / ∏ r_k) + ∑ max(0, log₂(r_k / ((c/2)*s))) + (log₂ c + 379/126) * d`,
3. **Deterministic Euclidean-Ball Non-Overflow & Lossless Round-Trip:**
   for EVERY `w : Fin d → ℤ` with `gsNorm r mu w ≤ c * √d * s` and row errors `≤ 1/16`,
   `∃ p, st.encode w = some p ∧ st.decodeFast p = some w ∧ st.decodeCanonical p = some w`! -/
theorem initParams_nonoverflow_and_bound {d : Nat} (M : Fin d → Fin d → Int)
    (D : Fin d → Nat) (csSq : Nat)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) {s c : ℝ}
    (hD0 : ∀ k, 0 < D k) (hcs0 : 0 < csSq) (hcs_lt : csSq < 2 ^ 42)
    (hr : ∀ k, 0 < r k) (hs : 0 < s) (hc : 0 < c)
    (hratio : ∀ k, (D k : ℝ) / (csSq : ℝ) = (r k) ^ 2 / (c * s) ^ 2) :
    let st := initParams M D csSq
    (∀ k, (st.ps k).shift ≤ 21) ∧
    st.B ≤ 25 * d ∧
    (st.B : ℝ) ≤
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / ((c / 2) * s)))) +
      (Real.logb 2 c + 379 / 126) * (d : ℝ) ∧
    ∀ w : Fin d → Int,
      gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s →
      (∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
          ((M j k : ℝ) / (2 : ℝ) ^ 63 - mu j k) * (w j : ℝ)| ≤ 1 / 16) →
      ∃ p : st.PackedVec,
        st.encode w = some p ∧ st.decodeFast p = some w ∧ st.decodeCanonical p = some w := by
  intro st
  have hsh : ∀ k, (st.ps k).shift ≤ 21 := fun k => (initSelectCoord_shift_le (hD0 k) hcs0 hcs_lt).1
  have hvalid : ∀ k, (st.ps k).shift = 0 → (st.ps k).mode = .unary ∧ (st.ps k).centered = true :=
    fun k => (initSelectCoord_shift_le (hD0 k) hcs0 hcs_lt).2.1
  have hphi_le24 : ∀ k, (initSelectCoord (D k) csSq).2 ≤ 24576 :=
    fun k => (initSelectCoord_shift_le (hD0 k) hcs0 hcs_lt).2.2
  have hsum_le : initPhiSum D csSq ≤ 24576 * d := by
    unfold initPhiSum
    calc ∑ k : Fin d, (initSelectCoord (D k) csSq).2
        ≤ ∑ _ : Fin d, 24576 := Finset.sum_le_sum fun k _ => hphi_le24 k
      _ = 24576 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hB_le25 : st.B ≤ 25 * d := by
    change initBudget D csSq ≤ 25 * d
    unfold initBudget
    rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
    omega
  have hB_eq_floor : (st.B : ℝ) ≤ (13 / 18 : ℝ) * (d : ℝ) + (initPhiSum D csSq : ℝ) / 1024 := by
    change ((initBudget D csSq : Nat) : ℝ) ≤ _
    unfold initBudget
    have hdiv := (floor_div_bounds (a := 13 * 512 * d + 9 * initPhiSum D csSq) (b := 9216) (by decide)).2
    have hrew : ((13 * 512 * d + 9 * initPhiSum D csSq : Nat) : ℝ) / (9216 : ℝ) =
        (13 / 18 : ℝ) * (d : ℝ) + (initPhiSum D csSq : ℝ) / 1024 := by
      push_cast; ring
    linarith
  have hformula : (st.B : ℝ) ≤
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / ((c / 2) * s)))) +
      (Real.logb 2 c + 379 / 126) * (d : ℝ) := by
    have hsum_phi : (13 / 18 : ℝ) * (d : ℝ) + (initPhiSum D csSq : ℝ) / 1024 ≤
        (∑ k : Fin d, max 0 (Real.logb 2 ((c / 2) * s / r k))) +
          (Real.logb 2 2 + (379 / 126 : ℝ)) * (d : ℝ) := by
      unfold initPhiSum
      rw [Nat.cast_sum, Finset.sum_div]
      have h1 : (13 / 18 : ℝ) * (d : ℝ) = ∑ _ : Fin d, (13 / 18 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h2 : (Real.logb 2 2 + (379 / 126 : ℝ)) * (d : ℝ) =
          ∑ _ : Fin d, (Real.logb 2 2 + (379 / 126 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hsand := (initSelectCoord_phi_sandwich (hD0 k) hcs0 hcs_lt hs hc (hratio k)).2
      have hopt := initSelectCoord_coordPhi_opt (hD0 k) hcs0 hcs_lt (hr k) hs hc (hratio k)
      have hc0 := twoModeC0_add_inv1024_le
      linarith
    have hlog_id := sum_max_logb_eq r hr hs (by linarith : (0 : ℝ) < c / 2)
    have hlog_half : Real.logb 2 (c / 2) = Real.logb 2 c - Real.logb 2 2 :=
      Real.logb_div (ne_of_gt hc) (by norm_num)
    rw [hlog_half] at hlog_id
    linarith
  refine ⟨hsh, hB_le25, hformula, ?_⟩
  intro w hR h_err
  have hlam_pos : 0 < (13 / 18 : ℝ) / (c * s) ^ 2 := by positivity
  have hlag := encodeVec2M_length_le_lagrangian M (by decide : 0 < 63) r mu st.ps w hr hlam_pos
    (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1 / 2) hvalid hR h_err
  have hlam_R2 : ((13 / 18 : ℝ) / (c * s) ^ 2) * (c * Real.sqrt (d : ℝ) * s) ^ 2 =
      (13 / 18 : ℝ) * (d : ℝ) := by
    have hsq_d : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hcs_ne : (c * s) ^ 2 ≠ 0 := by positivity
    calc ((13 / 18 : ℝ) / (c * s) ^ 2) * (c * Real.sqrt (d : ℝ) * s) ^ 2
        = ((13 / 18 : ℝ) / (c * s) ^ 2) * ((c * s) ^ 2 * (Real.sqrt (d : ℝ)) ^ 2) := by ring
      _ = ((13 / 18 : ℝ) / (c * s) ^ 2) * ((c * s) ^ 2 * (d : ℝ)) := by rw [hsq_d]
      _ = (13 / 18 : ℝ) * (d : ℝ) := by field_simp [hcs_ne]
  have hsum_ge : ∑ k : Fin d, coordPhi (st.ps k) (r k) ((13 / 18 : ℝ) / (c * s) ^ 2) (1 / 16) ≤
      (initPhiSum D csSq : ℝ) / 1024 := by
    unfold initPhiSum
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k _ =>
      (initSelectCoord_phi_sandwich (hD0 k) hcs0 hcs_lt hs hc (hratio k)).1
  have hlen_real : ((encodeVec2M st.ps (babaiEncodeQOff M 63 (fun k => (st.ps k).offset 63) w)).length : ℝ) ≤
      ((13 * 512 * d + 9 * initPhiSum D csSq : Nat) : ℝ) / (9216 : ℝ) := by
    have hrew : ((13 * 512 * d + 9 * initPhiSum D csSq : Nat) : ℝ) / (9216 : ℝ) =
        (13 / 18 : ℝ) * (d : ℝ) + (initPhiSum D csSq : ℝ) / 1024 := by
      push_cast; ring
    rw [hrew]; linarith
  have hlen_nat : (encodeVec2M st.ps (babaiEncodeQOff M 63 (fun k => (st.ps k).offset 63) w)).length ≤
      st.B := by
    change _ ≤ initBudget D csSq
    unfold initBudget
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hmul_r : ((encodeVec2M st.ps (babaiEncodeQOff M 63 (fun k => (st.ps k).offset 63) w)).length : ℝ) *
        (9216 : ℝ) ≤ ((13 * 512 * d + 9 * initPhiSum D csSq : Nat) : ℝ) := by
      rwa [le_div_iff₀ (by norm_num : (0 : ℝ) < 9216)] at hlen_real
    exact_mod_cast hmul_r
  have hisSome : (st.encode w).isSome := by
    rw [Babai2MParams.encode, encodePacked2M_isSome_iff]
    exact hlen_nat
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨p, hp, st.decodeFast_encode hp, st.decodeCanonical_encode hp⟩

end Compressor.Babai
