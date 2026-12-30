import Submission.W6.W6PolyTop34

/-!
# Wave-8 100%-Continuously-Sound Q16 1D/2D Continuous-PWL Bellman Certificate Verifier (`W8BellmanCert`)

Eliminates the `+34..+69` bit coordinate-box secant relaxation of Wave-7 Farkas LPs via a pure-`Int`
Q16 (`D16 = 65536`, `D24 = 256 * D16`) 1D/2D Continuous Piecewise-Linear Prefix-Potential Bellman
verifier with exact rational 1D-interval splitting (`checkStripQ16`) and monotone-reduced `z`-bin
verification (`O(b * M * K)` instead of `O(b * M * K^2)`).

Key components (zero `sorry`, zero `native_decide`, zero `VCVio`, strictly `[propext, Classical.choice, Quot.sound]`):
1. `psiHatR`: 16-line convex Q16 upper envelope proved `≥ Real.log (theta3 (π * exp (-u)))` for ALL `u : ℝ`
   from `W6MathElem`'s existing 20-segment bounds (`log_theta3_le_psiHatR`, `psiHatR_convex_comb`).
2. `checkStripQ16` & `checkStripQ16_sound`: pure-`Int` exact rational interval splitter proving
   `StepHolds ctx x y` for ALL real `(x, y)` in the 2D convex transition strip
   `{x ∈ [u, v], max(Ls)(x) ≤ y ≤ min(Us)(x)}` with zero polygon clipping and zero floating point.
3. `checkHalfCertQ16` & `checkHalfCertQ16_sound`: unified backward-induction verifier handling BOTH
   `1D-PWL` (`K = 1`) and monotone-reduced `2D-PWL` (`K > 1`), BOTH Half-1 and Half-2, and ANY `jStart`.
4. `checkBellmanCertQ16` & `checkBellmanCertQ16_sound`: dimension-agnostic master theorem connecting
   directly to `W6Top34BlockHyp` / `W6BlockHyp` (and future `d ≤ 180` extensions).
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

namespace HermiteSVP.W8.BellmanCert

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.PolyTop34

/-! ## Section 1: Q16 Constants & Exact 16-Line Convex `psiHatR` Envelope -/

def D16 : Nat := 65536
def S24 : Nat := 256  -- D24 = S24 * D16 = 16777216

/-- 16 symmetric Q16 affine lines `(m64, q16)` representing `(m64 / 64) * u + q16 / D16`.
    Strictly covers all 20 segments of `W6MathElem`'s `step_20` across all `u : ℝ`! -/
def PSI_LINES_16 : List (Int × Int) :=
  [(0, 26), (1, 1199), (2, 2286), (5, 3920), (7, 5017), (10, 6299),
   (13, 6301), (15, 6397), (17, 6397), (19, 6301), (22, 6299),
   (25, 5017), (27, 3920), (30, 2286), (31, 1199), (32, 26)]

noncomputable def psiHatLineR (p : Int × Int) (u : ℝ) : ℝ :=
  (p.1 : ℝ) / 64 * u + (p.2 : ℝ) / (D16 : ℝ)

noncomputable def psiHatFoldR (ls : List (Int × Int)) (init : ℝ) (u : ℝ) : ℝ :=
  ls.foldl (fun acc p => max acc (psiHatLineR p u)) init

noncomputable def psiHatR (u : ℝ) : ℝ :=
  psiHatFoldR PSI_LINES_16 0 u

private theorem psiHatFoldR_ge_init (ls : List (Int × Int)) (init u : ℝ) :
    init ≤ psiHatFoldR ls init u := by
  induction ls generalizing init with
  | nil => exact le_refl _
  | cons p ps ih => exact (le_max_left init _).trans (ih (max init (psiHatLineR p u)))

private theorem psiHatFoldR_ge_mem {ls : List (Int × Int)} {p : Int × Int}
    (hp : p ∈ ls) (init u : ℝ) :
    psiHatLineR p u ≤ psiHatFoldR ls init u := by
  induction ls generalizing init with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact (le_max_right init _).trans (psiHatFoldR_ge_init qs _ u)
    · exact ih hmem _

private theorem psiHatFoldR_le_iff (ls : List (Int × Int)) (init u R : ℝ) :
    psiHatFoldR ls init u ≤ R ↔ init ≤ R ∧ ∀ p ∈ ls, psiHatLineR p u ≤ R := by
  induction ls generalizing init with
  | nil => simp [psiHatFoldR]
  | cons q qs ih =>
    simp only [psiHatFoldR, List.foldl_cons] at *
    rw [ih (max init (psiHatLineR q u)), max_le_iff]
    constructor
    · rintro ⟨⟨hi, hq⟩, hqs⟩
      refine ⟨hi, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hm
      · exact hq
      · exact hqs p hm
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall q (List.mem_cons_self ..)⟩, fun p hp => hall p (List.mem_cons_of_mem _ hp)⟩

theorem psiHatR_le_iff (u R : ℝ) :
    psiHatR u ≤ R ↔ 0 ≤ R ∧ ∀ p ∈ PSI_LINES_16, psiHatLineR p u ≤ R :=
  psiHatFoldR_le_iff PSI_LINES_16 0 u R

theorem psiHatR_nonneg (u : ℝ) : 0 ≤ psiHatR u :=
  psiHatFoldR_ge_init PSI_LINES_16 0 u

theorem psiHatR_ge_line {p : Int × Int} (hp : p ∈ PSI_LINES_16) (u : ℝ) :
    psiHatLineR p u ≤ psiHatR u :=
  psiHatFoldR_ge_mem hp 0 u

theorem psiHatR_convex_comb {u1 u2 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    psiHatR ((1 - t) * u1 + t * u2) ≤ (1 - t) * psiHatR u1 + t * psiHatR u2 := by
  rw [psiHatR_le_iff]
  refine ⟨by nlinarith [psiHatR_nonneg u1, psiHatR_nonneg u2], fun p hp => ?_⟩
  have h1 : psiHatLineR p u1 ≤ psiHatR u1 := psiHatR_ge_line hp u1
  have h2 : psiHatLineR p u2 ≤ psiHatR u2 := psiHatR_ge_line hp u2
  have haff : psiHatLineR p ((1 - t) * u1 + t * u2) =
      (1 - t) * psiHatLineR p u1 + t * psiHatLineR p u2 := by
    unfold psiHatLineR; ring
  rw [haff]
  nlinarith

private theorem log_theta3_pi_exp_mono_w8 {x y : ℝ} (hxy : x ≤ y) :
    Real.log (theta3 (Real.pi * Real.exp y)) ≤ Real.log (theta3 (Real.pi * Real.exp x)) := by
  have hpos : 0 < theta3 (Real.pi * Real.exp y) := by
    rw [theta3_eq_one_add_two_pos (by positivity)]
    have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-(Real.pi * Real.exp y) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  exact Real.log_le_log hpos (HermiteSVP.W6.MathElem.theta3_antitone (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) Real.pi_pos.le))

private theorem log_theta3_neg_le_of_le {u a : ℝ} (hu : u ≤ -a) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ Real.log (theta3 (Real.pi * Real.exp a)) :=
  log_theta3_pi_exp_mono_w8 (by linarith)

private theorem log_theta3_pos_le_of_ge {u a : ℝ} (hu : a ≤ u) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ u / 2 + Real.log (theta3 (Real.pi * Real.exp a)) := by
  rw [log_theta3_pi_exp_neg]
  linarith [log_theta3_pi_exp_mono_w8 hu]

/-- Exact global upper bound: `Real.log (theta3 (π * exp (-u))) ≤ psiHatR u` for ALL `u : ℝ`! -/
theorem log_theta3_le_psiHatR (u : ℝ) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ psiHatR u := by
  -- Helper to pull a concrete `(m64, q16)` line from `PSI_LINES_16`
  have hline : ∀ p ∈ PSI_LINES_16, psiHatLineR p u ≤ psiHatR u := fun p hp => psiHatR_ge_line hp u
  by_cases hneg : u ≤ 0
  · by_cases h1 : u ≤ -1
    · have h := (log_theta3_neg_le_of_le (u := u) (a := 1) (by linarith)).trans log_theta3_pi_exp_one_le
      have hl := hline (0, 26) (by decide)
      unfold C2_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
    · by_cases h34 : u ≤ -(3 : ℝ) / 4
      · have h := (log_theta3_neg_le_of_le (u := u) (a := 3 / 4) (by linarith)).trans log_theta3_pi_exp_3qtr_le
        have hl := hline (1, 1199) (by decide)
        unfold C1q_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
      · by_cases h12 : u ≤ -(1 : ℝ) / 2
        · have h := (log_theta3_neg_le_of_le (u := u) (a := 1 / 2) (by linarith)).trans log_theta3_pi_exp_half_le
          have hl := hline (2, 2286) (by decide)
          unfold C1_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
        · by_cases h38 : u ≤ -(3 : ℝ) / 8
          · have h := (log_theta3_neg_le_of_le (u := u) (a := 3 / 8) (by linarith)).trans log_theta3_pi_exp_38th_le
            have hl := hline (5, 3920) (by decide)
            unfold C38_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
          · by_cases h14 : u ≤ -(1 : ℝ) / 4
            · have h := (log_theta3_neg_le_of_le (u := u) (a := 1 / 4) (by linarith)).trans log_theta3_pi_exp_qtr_le
              have hl := hline (7, 5017) (by decide)
              unfold C0q_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
            · by_cases h18 : u ≤ -(1 : ℝ) / 8
              · have h := (log_theta3_neg_le_of_le (u := u) (a := 1 / 8) (by linarith)).trans log_theta3_pi_exp_8th_le
                have hl := hline (10, 6299) (by decide)
                unfold C8_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
              · by_cases h116 : u ≤ -(1 : ℝ) / 16
                · have h := (log_theta3_neg_le_of_le (u := u) (a := 1 / 16) (by linarith)).trans log_theta3_pi_exp_16th_le
                  have hl := hline (13, 6301) (by decide)
                  unfold C16_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
                · have h0 : Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ Real.log (theta3 Real.pi) := by
                    have hm := log_theta3_pi_exp_mono_w8 (x := 0) (y := -u) (by linarith)
                    simpa using hm
                  have h := h0.trans log_theta3_pi_le
                  have hl := hline (15, 6397) (by decide)
                  unfold C0_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
  · by_cases h1 : 1 ≤ u
    · have h := (log_theta3_pos_le_of_ge (u := u) (a := 1) h1).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_one_le)
      have hl := hline (32, 26) (by decide)
      unfold C2_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
    · by_cases h34 : (3 : ℝ) / 4 ≤ u
      · have h := (log_theta3_pos_le_of_ge (u := u) (a := 3 / 4) h34).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_3qtr_le)
        have hl := hline (31, 1199) (by decide)
        unfold C1q_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
      · by_cases h12 : (1 : ℝ) / 2 ≤ u
        · have h := (log_theta3_pos_le_of_ge (u := u) (a := 1 / 2) h12).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_half_le)
          have hl := hline (30, 2286) (by decide)
          unfold C1_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
        · by_cases h38 : (3 : ℝ) / 8 ≤ u
          · have h := (log_theta3_pos_le_of_ge (u := u) (a := 3 / 8) h38).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_38th_le)
            have hl := hline (27, 3920) (by decide)
            unfold C38_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
          · by_cases h14 : (1 : ℝ) / 4 ≤ u
            · have h := (log_theta3_pos_le_of_ge (u := u) (a := 1 / 4) h14).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_qtr_le)
              have hl := hline (25, 5017) (by decide)
              unfold C0q_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
            · by_cases h18 : (1 : ℝ) / 8 ≤ u
              · have h := (log_theta3_pos_le_of_ge (u := u) (a := 1 / 8) h18).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_8th_le)
                have hl := hline (22, 6299) (by decide)
                unfold C8_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
              · by_cases h116 : (1 : ℝ) / 16 ≤ u
                · have h := (log_theta3_pos_le_of_ge (u := u) (a := 1 / 16) h116).trans (add_le_add (le_refl (u / 2)) log_theta3_pi_exp_16th_le)
                  have hl := hline (19, 6301) (by decide)
                  unfold C16_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith
                · have h0 : Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ u / 2 + Real.log (theta3 Real.pi) := by
                    have hp := log_theta3_pos_le_of_ge (u := u) (a := 0) (by linarith)
                    simpa using hp
                  have h := h0.trans (add_le_add (le_refl (u / 2)) log_theta3_pi_le)
                  have hl := hline (17, 6397) (by decide)
                  unfold C0_Q24 D24 at h; unfold psiHatLineR D16 at hl; norm_num at h hl; linarith

/-- Pure-`Int` exact check that `psiHatR (uN / (uD * D16)) ≤ rhsN / (rhsD * D16)` (`uD > 0`, `rhsD > 0`). -/
def checkPsiHatRat (uN uD rhsN rhsD : Int) : Bool :=
  let rhsSc := 64 * rhsN * uD
  decide (0 ≤ rhsN) &&
  PSI_LINES_16.all (fun p => decide ((p.1 * uN + 64 * p.2 * uD) * rhsD ≤ rhsSc))

theorem checkPsiHatRat_sound {uN uD rhsN rhsD : Int}
    (huD : 0 < uD) (hrhsD : 0 < rhsD)
    (hchk : checkPsiHatRat uN uD rhsN rhsD = true) :
    psiHatR ((uN : ℝ) / ((uD : ℝ) * (D16 : ℝ))) ≤ (rhsN : ℝ) / ((rhsD : ℝ) * (D16 : ℝ)) := by
  unfold checkPsiHatRat at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
  have huDR : (0 : ℝ) < (uD : ℝ) := Int.cast_pos.mpr huD
  have hrDR : (0 : ℝ) < (rhsD : ℝ) := Int.cast_pos.mpr hrhsD
  rw [psiHatR_le_iff]
  refine ⟨div_nonneg (by exact_mod_cast hchk.1) (by positivity), fun p hp => ?_⟩
  have hi : (p.1 * uN + 64 * p.2 * uD) * rhsD ≤ 64 * rhsN * uD := hchk.2 p hp
  have hr : ((p.1 : ℝ) * (uN : ℝ) + 64 * (p.2 : ℝ) * (uD : ℝ)) * (rhsD : ℝ) ≤
      64 * (rhsN : ℝ) * (uD : ℝ) := by exact_mod_cast hi
  unfold psiHatLineR
  have hden : (0 : ℝ) < 64 * (uD : ℝ) * (rhsD : ℝ) * (D16 : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hr hden.le
  have hlhs : ((p.1 : ℝ) * (uN : ℝ) + 64 * (p.2 : ℝ) * (uD : ℝ)) * (rhsD : ℝ) /
      (64 * (uD : ℝ) * (rhsD : ℝ) * (D16 : ℝ)) =
      (p.1 : ℝ) / 64 * ((uN : ℝ) / ((uD : ℝ) * (D16 : ℝ))) + (p.2 : ℝ) / (D16 : ℝ) := by
    field_simp [huDR.ne', hrDR.ne', hD16.ne']
  have hrhs : 64 * (rhsN : ℝ) * (uD : ℝ) / (64 * (uD : ℝ) * (rhsD : ℝ) * (D16 : ℝ)) =
      (rhsN : ℝ) / ((rhsD : ℝ) * (D16 : ℝ)) := by
    field_simp [huDR.ne', hrDR.ne', hD16.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-! ## Section 2: Pure-`Int` 1D-Interval-Splitter (`checkStripQ16`) & Continuous Soundness -/

/-- Exact rational affine line `y = (aN * x + bN / D16) / aD` (`aD > 0`). -/
structure AffLine where
  aN : Int
  aD : Int
  bN : Int
  deriving DecidableEq, Repr

noncomputable def AffLine.evalR (L : AffLine) (x : ℝ) : ℝ :=
  ((L.aN : ℝ) * x + (L.bN : ℝ) / (D16 : ℝ)) / (L.aD : ℝ)

def lineLeAt (L1 L2 : AffLine) (xN xD : Int) : Bool :=
  decide ((L1.aN * xN + L1.bN * xD) * L2.aD ≤ (L2.aN * xN + L2.bN * xD) * L1.aD)

def lineLtAt (L1 L2 : AffLine) (xN xD : Int) : Bool :=
  decide ((L1.aN * xN + L1.bN * xD) * L2.aD < (L2.aN * xN + L2.bN * xD) * L1.aD)

def lineIntersect (L1 L2 : AffLine) : Option (Int × Int) :=
  let den := L1.aN * L2.aD - L2.aN * L1.aD
  if den = 0 then none
  else
    let num := L2.bN * L1.aD - L1.bN * L2.aD
    if den < 0 then some (-num, -den) else some (num, den)

private theorem lineLeAt_sound {L1 L2 : AffLine} {xN xD : Int}
    (h1 : 0 < L1.aD) (h2 : 0 < L2.aD) (hxD : 0 < xD)
    (hchk : lineLeAt L1 L2 xN xD = true) :
    L1.evalR ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) ≤ L2.evalR ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) := by
  have hi := of_decide_eq_true hchk
  have hr : ((L1.aN : ℝ) * (xN : ℝ) + (L1.bN : ℝ) * (xD : ℝ)) * (L2.aD : ℝ) ≤
      ((L2.aN : ℝ) * (xN : ℝ) + (L2.bN : ℝ) * (xD : ℝ)) * (L1.aD : ℝ) := by exact_mod_cast hi
  have h1R : (0 : ℝ) < (L1.aD : ℝ) := Int.cast_pos.mpr h1
  have h2R : (0 : ℝ) < (L2.aD : ℝ) := Int.cast_pos.mpr h2
  have hxDR : (0 : ℝ) < (xD : ℝ) := Int.cast_pos.mpr hxD
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
  have hden : (0 : ℝ) < (L1.aD : ℝ) * (L2.aD : ℝ) * (xD : ℝ) * (D16 : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hr hden.le
  unfold AffLine.evalR
  have hl : ((L1.aN : ℝ) * (xN : ℝ) + (L1.bN : ℝ) * (xD : ℝ)) * (L2.aD : ℝ) /
      ((L1.aD : ℝ) * (L2.aD : ℝ) * (xD : ℝ) * (D16 : ℝ)) =
      ((L1.aN : ℝ) * ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) + (L1.bN : ℝ) / (D16 : ℝ)) / (L1.aD : ℝ) := by
    field_simp [h1R.ne', h2R.ne', hxDR.ne', hD16.ne']
  have hr' : ((L2.aN : ℝ) * (xN : ℝ) + (L2.bN : ℝ) * (xD : ℝ)) * (L1.aD : ℝ) /
      ((L1.aD : ℝ) * (L2.aD : ℝ) * (xD : ℝ) * (D16 : ℝ)) =
      ((L2.aN : ℝ) * ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) + (L2.bN : ℝ) / (D16 : ℝ)) / (L2.aD : ℝ) := by
    field_simp [h1R.ne', h2R.ne', hxDR.ne', hD16.ne']
  rw [hl, hr'] at hdiv; exact hdiv

private theorem lineLtAt_sound {L1 L2 : AffLine} {xN xD : Int}
    (h1 : 0 < L1.aD) (h2 : 0 < L2.aD) (hxD : 0 < xD)
    (hchk : lineLtAt L1 L2 xN xD = true) :
    L1.evalR ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) < L2.evalR ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) := by
  have hi := of_decide_eq_true hchk
  have hr : ((L1.aN : ℝ) * (xN : ℝ) + (L1.bN : ℝ) * (xD : ℝ)) * (L2.aD : ℝ) <
      ((L2.aN : ℝ) * (xN : ℝ) + (L2.bN : ℝ) * (xD : ℝ)) * (L1.aD : ℝ) := by exact_mod_cast hi
  have h1R : (0 : ℝ) < (L1.aD : ℝ) := Int.cast_pos.mpr h1
  have h2R : (0 : ℝ) < (L2.aD : ℝ) := Int.cast_pos.mpr h2
  have hxDR : (0 : ℝ) < (xD : ℝ) := Int.cast_pos.mpr hxD
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
  have hden : (0 : ℝ) < (L1.aD : ℝ) * (L2.aD : ℝ) * (xD : ℝ) * (D16 : ℝ) := by positivity
  have hdiv := div_lt_div_of_pos_right hr hden
  unfold AffLine.evalR
  have hl : ((L1.aN : ℝ) * (xN : ℝ) + (L1.bN : ℝ) * (xD : ℝ)) * (L2.aD : ℝ) /
      ((L1.aD : ℝ) * (L2.aD : ℝ) * (xD : ℝ) * (D16 : ℝ)) =
      ((L1.aN : ℝ) * ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) + (L1.bN : ℝ) / (D16 : ℝ)) / (L1.aD : ℝ) := by
    field_simp [h1R.ne', h2R.ne', hxDR.ne', hD16.ne']
  have hr' : ((L2.aN : ℝ) * (xN : ℝ) + (L2.bN : ℝ) * (xD : ℝ)) * (L1.aD : ℝ) /
      ((L1.aD : ℝ) * (L2.aD : ℝ) * (xD : ℝ) * (D16 : ℝ)) =
      ((L2.aN : ℝ) * ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) + (L2.bN : ℝ) / (D16 : ℝ)) / (L2.aD : ℝ) := by
    field_simp [h1R.ne', h2R.ne', hxDR.ne', hD16.ne']
  rw [hl, hr'] at hdiv; exact hdiv

private theorem lineIntersect_sound {L1 L2 : AffLine} {tN tD : Int}
    (h1 : 0 < L1.aD) (h2 : 0 < L2.aD)
    (heq : lineIntersect L1 L2 = some (tN, tD)) :
    0 < tD ∧ L1.evalR ((tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))) = L2.evalR ((tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))) := by
  unfold lineIntersect at heq
  set den := L1.aN * L2.aD - L2.aN * L1.aD
  set num := L2.bN * L1.aD - L1.bN * L2.aD
  by_cases hz : den = 0
  · simp [hz] at heq
  · simp only [hz, ↓reduceIte] at heq
    have h1R : (0 : ℝ) < (L1.aD : ℝ) := Int.cast_pos.mpr h1
    have h2R : (0 : ℝ) < (L2.aD : ℝ) := Int.cast_pos.mpr h2
    have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
    by_cases hneg : den < 0
    · simp only [hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have htD : 0 < -den := by omega
      have htDR : (0 : ℝ) < ((-den : Int) : ℝ) := Int.cast_pos.mpr htD
      refine ⟨htD, ?_⟩
      unfold AffLine.evalR
      have hdenR : ((-den : Int) : ℝ) = -((L1.aN : ℝ) * (L2.aD : ℝ) - (L2.aN : ℝ) * (L1.aD : ℝ)) := by
        dsimp [den]; push_cast; ring
      have hnumR : ((-num : Int) : ℝ) = -((L2.bN : ℝ) * (L1.aD : ℝ) - (L1.bN : ℝ) * (L2.aD : ℝ)) := by
        dsimp [num]; push_cast; ring
      field_simp [h1R.ne', h2R.ne', htDR.ne', hD16.ne']
      rw [hdenR, hnumR]; ring
    · simp only [hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have htD : 0 < den := by omega
      have htDR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr htD
      refine ⟨htD, ?_⟩
      unfold AffLine.evalR
      have hdenR : (den : ℝ) = (L1.aN : ℝ) * (L2.aD : ℝ) - (L2.aN : ℝ) * (L1.aD : ℝ) := by
        dsimp [den]; push_cast; ring
      have hnumR : (num : ℝ) = (L2.bN : ℝ) * (L1.aD : ℝ) - (L1.bN : ℝ) * (L2.aD : ℝ) := by
        dsimp [num]; push_cast; ring
      field_simp [h1R.ne', h2R.ne', htDR.ne', hD16.ne']
      rw [hdenR, hnumR]; ring

private theorem affLine_evalR_comb (L : AffLine) (x1 x2 t : ℝ) :
    L.evalR ((1 - t) * x1 + t * x2) = (1 - t) * L.evalR x1 + t * L.evalR x2 := by
  unfold AffLine.evalR; ring

private theorem affLine_le_on_seg {L1 L2 : AffLine} {u v x : ℝ}
    (hu : u ≤ x) (hv : x ≤ v)
    (h1 : L1.evalR u ≤ L2.evalR u) (h2 : L1.evalR v ≤ L2.evalR v) :
    L1.evalR x ≤ L2.evalR x := by
  by_cases huv : u = v
  · subst huv; have : x = u := le_antisymm hv hu; subst this; exact h1
  · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne (le_trans hu hv) huv)
    set t := (x - u) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hx : x = (1 - t) * u + t * v := by dsimp [t]; field_simp [hpos.ne']; ring
    rw [hx, affLine_evalR_comb, affLine_evalR_comb]
    by_cases ht_z : t = 0
    · rw [ht_z]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_z)
      nlinarith

private theorem affLine_lt_on_seg {L1 L2 : AffLine} {u v x : ℝ}
    (hu : u ≤ x) (hv : x ≤ v)
    (h1 : L1.evalR u < L2.evalR u) (h2 : L1.evalR v < L2.evalR v) :
    L1.evalR x < L2.evalR x := by
  by_cases huv : u = v
  · subst huv; have : x = u := le_antisymm hv hu; subst this; exact h1
  · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne (le_trans hu hv) huv)
    set t := (x - u) / (v - u)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hx : x = (1 - t) * u + t * v := by dsimp [t]; field_simp [hpos.ne']; ring
    rw [hx, affLine_evalR_comb, affLine_evalR_comb]
    by_cases ht_z : t = 0
    · rw [ht_z]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_z)
      nlinarith

/-- Linear interpolation on segment `[x0/D16, x1/D16]` between values `y0/D16` and `y1/D16`. -/
noncomputable def evalSegR (x0 x1 y0 y1 : Int) (x : ℝ) : ℝ :=
  ((y0 : ℝ) + ((y1 - y0 : Int) : ℝ) * (x * (D16 : ℝ) - (x0 : ℝ)) / ((x1 - x0 : Int) : ℝ)) / (D16 : ℝ)

private theorem evalSegR_comb {x0 x1 y0 y1 : Int} (xA xB t : ℝ) :
    evalSegR x0 x1 y0 y1 ((1 - t) * xA + t * xB) =
      (1 - t) * evalSegR x0 x1 y0 y1 xA + t * evalSegR x0 x1 y0 y1 xB := by
  unfold evalSegR; ring

private theorem evalSegR_mono_y {x0 x1 y0 y1 z0 z1 : Int} {x : ℝ}
    (hdx : x0 < x1) (hx0 : (x0 : ℝ) / (D16 : ℝ) ≤ x) (hx1 : x ≤ (x1 : ℝ) / (D16 : ℝ))
    (hy0 : y0 ≤ z0) (hy1 : y1 ≤ z1) :
    evalSegR x0 x1 y0 y1 x ≤ evalSegR x0 x1 z0 z1 x := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
  have hdxR : (0 : ℝ) < ((x1 - x0 : Int) : ℝ) := by exact_mod_cast (show (0 : Int) < x1 - x0 by omega)
  have hlo : (x0 : ℝ) ≤ x * (D16 : ℝ) := (div_le_iff₀ hD16).mp hx0
  have hhi : x * (D16 : ℝ) ≤ (x1 : ℝ) := (le_div_iff₀ hD16).mp hx1
  set t := (x * (D16 : ℝ) - (x0 : ℝ)) / ((x1 - x0 : Int) : ℝ)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hdxR.le
  have ht1 : t ≤ 1 := (div_le_one hdxR).mpr (by push_cast; linarith)
  have hrew : ∀ (a b : Int), evalSegR x0 x1 a b x = ((1 - t) * (a : ℝ) + t * (b : ℝ)) / (D16 : ℝ) := by
    intro a b; unfold evalSegR; dsimp [t]; push_cast; field_simp [hdxR.ne', hD16.ne']; ring
  rw [hrew y0 y1, hrew z0 z1]
  have hy0R : (y0 : ℝ) ≤ (z0 : ℝ) := Int.cast_le.mpr hy0
  have hy1R : (y1 : ℝ) ≤ (z1 : ℝ) := Int.cast_le.mpr hy1
  exact div_le_div_of_nonneg_right (by nlinarith) hD16.le

/-- Parameters for a single Bellman step transition cell `(i, j)`. -/
structure StepCtx where
  sh16   : Int
  lamN   : Int
  lamD   : Int   -- > 0
  x0     : Int
  x1     : Int   -- x0 < x1
  yc0    : Int
  yc1    : Int
  y0     : Int
  y1     : Int   -- y0 < y1
  yn0    : Int
  yn1    : Int
  usePsi : Bool
  deriving DecidableEq, Repr

/-- The exact continuous real Bellman step inequality on cell `ctx`. -/
def StepHolds (ctx : StepCtx) (x y : ℝ) : Prop :=
  (if ctx.usePsi then psiHatR ((ctx.sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
    ((ctx.lamN : ℝ) / (ctx.lamD : ℝ)) * (y - x) +
    evalSegR ctx.y0 ctx.y1 ctx.yn0 ctx.yn1 y ≤
  evalSegR ctx.x0 ctx.x1 ctx.yc0 ctx.yc1 x

theorem stepHolds_convex_comb {ctx : StepCtx} {xA yA xB yB t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : StepHolds ctx xA yA) (hB : StepHolds ctx xB yB) :
    StepHolds ctx ((1 - t) * xA + t * xB) ((1 - t) * yA + t * yB) := by
  unfold StepHolds at hA hB ⊢
  rw [evalSegR_comb xA xB t, evalSegR_comb yA yB t]
  have hlin_lam : ((ctx.lamN : ℝ) / (ctx.lamD : ℝ)) * (((1 - t) * yA + t * yB) - ((1 - t) * xA + t * xB)) =
      (1 - t) * (((ctx.lamN : ℝ) / (ctx.lamD : ℝ)) * (yA - xA)) +
      t * (((ctx.lamN : ℝ) / (ctx.lamD : ℝ)) * (yB - xB)) := by ring
  rw [hlin_lam]
  cases hpsi : ctx.usePsi
  · simp only [hpsi, Bool.false_eq_true, ↓reduceIte, zero_add] at hA hB ⊢
    nlinarith
  · simp only [hpsi, ↓reduceIte] at hA hB ⊢
    have harg : (ctx.sh16 : ℝ) / (D16 : ℝ) + ((1 - t) * xA + t * xB) - ((1 - t) * yA + t * yB) =
        (1 - t) * ((ctx.sh16 : ℝ) / (D16 : ℝ) + xA - yA) +
        t * ((ctx.sh16 : ℝ) / (D16 : ℝ) + xB - yB) := by ring
    rw [harg]
    have hconv := psiHatR_convex_comb (u1 := (ctx.sh16 : ℝ) / (D16 : ℝ) + xA - yA)
      (u2 := (ctx.sh16 : ℝ) / (D16 : ℝ) + xB - yB) ht0 ht1
    nlinarith

/-- Pure-`Int` exact verification of `StepHolds ctx (xN/(xD*D16)) (L.evalR (xN/(xD*D16)))`. -/
def checkCornerQ16 (xN xD : Int) (L : AffLine) (ctx : StepCtx) : Bool :=
  let yN := L.aN * xN + L.bN * xD
  let yD := L.aD * xD
  let dx := ctx.x1 - ctx.x0
  let dy := ctx.y1 - ctx.y0
  let wcur := (ctx.yc0 * dx * xD + (ctx.yc1 - ctx.yc0) * (xN - ctx.x0 * xD)) * L.aD * dy * ctx.lamD
  let wnxt := (ctx.yn0 * dy * yD + (ctx.yn1 - ctx.yn0) * (yN - ctx.y0 * yD)) * dx * ctx.lamD
  let lterm := ctx.lamN * (yN - xN * L.aD) * dx * dy
  let rhsN := wcur - wnxt - lterm
  let rhsD := yD * dx * dy * ctx.lamD
  if ctx.usePsi then
    checkPsiHatRat (ctx.sh16 * yD + xN * L.aD - yN) yD rhsN rhsD
  else
    decide (0 ≤ rhsN)

theorem checkCornerQ16_sound {xN xD : Int} {L : AffLine} {ctx : StepCtx}
    (hxD : 0 < xD) (haD : 0 < L.aD) (hdx : ctx.x0 < ctx.x1) (hdy : ctx.y0 < ctx.y1)
    (hlamD : 0 < ctx.lamD)
    (hchk : checkCornerQ16 xN xD L ctx = true) :
    StepHolds ctx ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))) (L.evalR ((xN : ℝ) / ((xD : ℝ) * (D16 : ℝ)))) := by
  unfold checkCornerQ16 at hchk
  set yN := L.aN * xN + L.bN * xD
  set yD := L.aD * xD
  set dx := ctx.x1 - ctx.x0
  set dy := ctx.y1 - ctx.y0
  set wcur := (ctx.yc0 * dx * xD + (ctx.yc1 - ctx.yc0) * (xN - ctx.x0 * xD)) * L.aD * dy * ctx.lamD
  set wnxt := (ctx.yn0 * dy * yD + (ctx.yn1 - ctx.yn0) * (yN - ctx.y0 * yD)) * dx * ctx.lamD
  set lterm := ctx.lamN * (yN - xN * L.aD) * dx * dy
  set rhsN := wcur - wnxt - lterm
  set rhsD := yD * dx * dy * ctx.lamD
  have hyD : 0 < yD := Int.mul_pos haD hxD
  have hdx_pos : 0 < dx := by omega
  have hdy_pos : 0 < dy := by omega
  have hrhsD : 0 < rhsD := Int.mul_pos (Int.mul_pos (Int.mul_pos hyD hdx_pos) hdy_pos) hlamD
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
  have hxDR : (0 : ℝ) < (xD : ℝ) := Int.cast_pos.mpr hxD
  have haDR : (0 : ℝ) < (L.aD : ℝ) := Int.cast_pos.mpr haD
  have hyDR : (0 : ℝ) < (yD : ℝ) := Int.cast_pos.mpr hyD
  have hdxR : (0 : ℝ) < (dx : ℝ) := Int.cast_pos.mpr hdx_pos
  have hdyR : (0 : ℝ) < (dy : ℝ) := Int.cast_pos.mpr hdy_pos
  have hlamDR : (0 : ℝ) < (ctx.lamD : ℝ) := Int.cast_pos.mpr hlamD
  have hrhsDR : (0 : ℝ) < (rhsD : ℝ) := Int.cast_pos.mpr hrhsD
  set xR : ℝ := (xN : ℝ) / ((xD : ℝ) * (D16 : ℝ))
  set yR : ℝ := L.evalR xR
  have hyR_eq : yR = (yN : ℝ) / ((yD : ℝ) * (D16 : ℝ)) := by
    dsimp [yR, xR, AffLine.evalR, yN, yD]
    push_cast; field_simp [hxDR.ne', haDR.ne', hD16.ne']
  -- Exact algebraic identity: `rhsN / (rhsD * D16) = evalSegR_cur(xR) - evalSegR_nxt(yR) - (lamN/lamD)*(yR - xR)`
  have hrhs_id : (rhsN : ℝ) / ((rhsD : ℝ) * (D16 : ℝ)) =
      evalSegR ctx.x0 ctx.x1 ctx.yc0 ctx.yc1 xR -
      evalSegR ctx.y0 ctx.y1 ctx.yn0 ctx.yn1 yR -
      ((ctx.lamN : ℝ) / (ctx.lamD : ℝ)) * (yR - xR) := by
    rw [hyR_eq]
    unfold evalSegR
    dsimp [rhsN, rhsD, wcur, wnxt, lterm, xR, dx, dy, yD]
    push_cast
    field_simp [hxDR.ne', haDR.ne', hD16.ne', hlamDR.ne',
      (show (ctx.x1 : ℝ) - (ctx.x0 : ℝ) ≠ 0 by exact_mod_cast hdx_pos.ne'),
      (show (ctx.y1 : ℝ) - (ctx.y0 : ℝ) ≠ 0 by exact_mod_cast hdy_pos.ne')]
  unfold StepHolds
  cases hpsi : ctx.usePsi
  · simp only [hpsi, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
    have hnn : 0 ≤ rhsN := of_decide_eq_true hchk
    have hdiv : (0 : ℝ) ≤ (rhsN : ℝ) / ((rhsD : ℝ) * (D16 : ℝ)) :=
      div_nonneg (by exact_mod_cast hnn) (by positivity)
    rw [hrhs_id] at hdiv; linarith
  · simp only [hpsi, ↓reduceIte] at hchk ⊢
    have hph := checkPsiHatRat_sound hyD hrhsD hchk
    have harg : (ctx.sh16 : ℝ) / (D16 : ℝ) + xR - yR =
        ((ctx.sh16 * yD + xN * L.aD - yN : Int) : ℝ) / ((yD : ℝ) * (D16 : ℝ)) := by
      rw [hyR_eq]; dsimp [xR, yD]; push_cast
      field_simp [hxDR.ne', haDR.ne', hD16.ne']
    rw [harg]; linarith [hph, hrhs_id]

private def findDomMax (Ls : List AffLine) (uN uD vN vD : Int) : Option AffLine :=
  Ls.find? fun L => Ls.all fun L2 => lineLeAt L2 L uN uD && lineLeAt L2 L vN vD

private def findDomMin (Us : List AffLine) (uN uD vN vD : Int) : Option AffLine :=
  Us.find? fun U => Us.all fun U2 => lineLeAt U U2 uN uD && lineLeAt U U2 vN vD

private def findFirstSplit (ls : List AffLine) (uN uD vN vD : Int) : Option (Int × Int) :=
  match ls with
  | [] => none
  | a :: rest =>
    match rest.findSome? (fun b =>
      match lineIntersect a b with
      | none => none
      | some (tN, tD) => if uN * tD < tN * uD && tN * vD < vN * tD then some (tN, tD) else none) with
    | some pt => some pt
    | none => findFirstSplit rest uN uD vN vD

/-- Pure-`Int` recursive 1D-interval splitter verifying `StepHolds ctx x y` on EVERY real `(x, y)`
    in `{x ∈ [uN/(uD*D16), vN/(vD*D16)], ∀ L ∈ Ls, L(x) ≤ y, ∀ U ∈ Us, y ≤ U(x)}`! -/
def checkStripQ16 (fuel : Nat) (uN uD vN vD : Int) (Ls Us : List AffLine) (ctx : StepCtx) : Bool :=
  if uN * vD > vN * uD then true
  else if Ls.any (fun L => Us.any (fun U => lineLtAt U L uN uD && lineLtAt U L vN vD)) then true
  else
    match findDomMax Ls uN uD vN vD, findDomMin Us uN uD vN vD with
    | some Ldom, some Udom =>
      let leU := lineLeAt Ldom Udom uN uD
      let leV := lineLeAt Ldom Udom vN vD
      if !leU && !leV then true
      else if leU && leV then
        checkCornerQ16 uN uD Ldom ctx && checkCornerQ16 uN uD Udom ctx &&
        checkCornerQ16 vN vD Ldom ctx && checkCornerQ16 vN vD Udom ctx
      else
        match lineIntersect Ldom Udom with
        | none => false
        | some (tN, tD) =>
          if leU then
            checkCornerQ16 uN uD Ldom ctx && checkCornerQ16 uN uD Udom ctx &&
            checkCornerQ16 tN tD Ldom ctx
          else
            checkCornerQ16 tN tD Ldom ctx &&
            checkCornerQ16 vN vD Ldom ctx && checkCornerQ16 vN vD Udom ctx
    | mL, mU =>
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        let sp := match mL with
          | none => findFirstSplit Ls uN uD vN vD
          | some _ => none
        let sp := match sp with
          | some pt => some pt
          | none => findFirstSplit Us uN uD vN vD
        match sp with
        | none => false
        | some (tN, tD) =>
          checkStripQ16 fuel' uN uD tN tD Ls Us ctx &&
          checkStripQ16 fuel' tN tD vN vD Ls Us ctx

private theorem findDomMax_sound {Ls : List AffLine} {uN uD vN vD : Int} {Ldom : AffLine}
    (h : findDomMax Ls uN uD vN vD = some Ldom) :
    Ldom ∈ Ls ∧ ∀ L2 ∈ Ls, lineLeAt L2 Ldom uN uD = true ∧ lineLeAt L2 Ldom vN vD = true := by
  unfold findDomMax at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [List.all_eq_true, Bool.and_eq_true] at hpred
  exact ⟨hmem, hpred⟩

private theorem findDomMin_sound {Us : List AffLine} {uN uD vN vD : Int} {Udom : AffLine}
    (h : findDomMin Us uN uD vN vD = some Udom) :
    Udom ∈ Us ∧ ∀ U2 ∈ Us, lineLeAt Udom U2 uN uD = true ∧ lineLeAt Udom U2 vN vD = true := by
  unfold findDomMin at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [List.all_eq_true, Bool.and_eq_true] at hpred
  exact ⟨hmem, hpred⟩

private theorem findFirstSplit_pos {ls : List AffLine} {uN uD vN vD tN tD : Int}
    (hpos : ∀ L ∈ ls, 0 < L.aD)
    (h : findFirstSplit ls uN uD vN vD = some (tN, tD)) :
    0 < tD := by
  induction ls with
  | nil => simp [findFirstSplit] at h
  | cons a rest ih =>
    unfold findFirstSplit at h
    have ha : 0 < a.aD := hpos a (List.mem_cons_self ..)
    have hrest : ∀ L ∈ rest, 0 < L.aD := fun L hL => hpos L (List.mem_cons_of_mem _ hL)
    cases hf : rest.findSome? (fun b =>
      match lineIntersect a b with
      | none => none
      | some (tN, tD) => if uN * tD < tN * uD && tN * vD < vN * tD then some (tN, tD) else none) with
    | some pt =>
      rw [hf] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨b, hb_mem, hb_eq⟩ := List.exists_of_findSome?_eq_some hf
      cases hi : lineIntersect a b with
      | none => rw [hi] at hb_eq; cases hb_eq
      | some q =>
        rw [hi] at hb_eq
        by_cases hc : (uN * q.2 < q.1 * uD && q.1 * vD < vN * q.2) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hb_eq
          rcases Prod.mk.inj hb_eq with ⟨rfl, rfl⟩
          exact (lineIntersect_sound ha (hrest b hb_mem) hi).1
        · simp [hc] at hb_eq
    | none =>
      rw [hf] at h
      exact ih hrest h

private theorem stepHolds_on_quad {ctx : StepCtx} {L U : AffLine} {u v x y : ℝ}
    (hux : u ≤ x) (hxv : x ≤ v) (hLy : L.evalR x ≤ y) (hyU : y ≤ U.evalR x)
    (hLu : StepHolds ctx u (L.evalR u)) (hUu : StepHolds ctx u (U.evalR u))
    (hLv : StepHolds ctx v (L.evalR v)) (hUv : StepHolds ctx v (U.evalR v)) :
    StepHolds ctx x y := by
  -- Step 1: get StepHolds at (x, L(x)) and (x, U(x)) by convex combination along [u, v]
  have hLx : StepHolds ctx x (L.evalR x) := by
    by_cases huv : u = v
    · subst huv; have : x = u := le_antisymm hxv hux; subst this; exact hLu
    · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne (le_trans hux hxv) huv)
      set t := (x - u) / (v - u)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hux) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hx : x = (1 - t) * u + t * v := by dsimp [t]; field_simp [hpos.ne']; ring
      have h := stepHolds_convex_comb ht0 ht1 hLu hLv
      rwa [← hx, ← affLine_evalR_comb, ← hx] at h
  have hUx : StepHolds ctx x (U.evalR x) := by
    by_cases huv : u = v
    · subst huv; have : x = u := le_antisymm hxv hux; subst this; exact hUu
    · have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne (le_trans hux hxv) huv)
      set t := (x - u) / (v - u)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hux) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hx : x = (1 - t) * u + t * v := by dsimp [t]; field_simp [hpos.ne']; ring
      have h := stepHolds_convex_comb ht0 ht1 hUu hUv
      rwa [← hx, ← affLine_evalR_comb, ← hx] at h
  -- Step 2: get StepHolds at (x, y) by convex combination along [L(x), U(x)]
  by_cases hLU : L.evalR x = U.evalR x
  · have : y = L.evalR x := le_antisymm (by linarith) hLy; subst this; exact hLx
  · have hpos : 0 < U.evalR x - L.evalR x := sub_pos.mpr (lt_of_le_of_ne (le_trans hLy hyU) hLU)
    set s := (y - L.evalR x) / (U.evalR x - L.evalR x)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hLy) hpos.le
    have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hy : y = (1 - s) * L.evalR x + s * U.evalR x := by dsimp [s]; field_simp [hpos.ne']; ring
    have hx : x = (1 - s) * x + s * x := by ring
    have h := stepHolds_convex_comb hs0 hs1 hLx hUx
    rwa [← hx, ← hy] at h

private theorem lineLeAt_false_iff_lt {L1 L2 : AffLine} {xN xD : Int}
    (h : lineLeAt L1 L2 xN xD = false) : lineLtAt L2 L1 xN xD = true := by
  unfold lineLeAt at h; unfold lineLtAt
  simp only [decide_eq_false_iff_not] at h
  simp only [decide_eq_true_eq]
  omega

/-- MASTER GEOMETRIC THEOREM: `checkStripQ16 = true` proves `StepHolds ctx x y` for ALL real `(x, y)`
    in the 2D convex transition strip! -/
theorem checkStripQ16_sound {fuel : Nat} {uN uD vN vD : Int} {Ls Us : List AffLine} {ctx : StepCtx}
    (huD : 0 < uD) (hvD : 0 < vD)
    (hLpos : ∀ L ∈ Ls, 0 < L.aD) (hUpos : ∀ U ∈ Us, 0 < U.aD)
    (hdx : ctx.x0 < ctx.x1) (hdy : ctx.y0 < ctx.y1) (hlamD : 0 < ctx.lamD)
    (hchk : checkStripQ16 fuel uN uD vN vD Ls Us ctx = true)
    {x y : ℝ}
    (hux : (uN : ℝ) / ((uD : ℝ) * (D16 : ℝ)) ≤ x)
    (hxv : x ≤ (vN : ℝ) / ((vD : ℝ) * (D16 : ℝ)))
    (hLs : ∀ L ∈ Ls, L.evalR x ≤ y)
    (hUs : ∀ U ∈ Us, y ≤ U.evalR x) :
    StepHolds ctx x y := by
  induction fuel generalizing uN uD vN vD with
  | zero =>
    unfold checkStripQ16 at hchk
    have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
    have huDR : (0 : ℝ) < (uD : ℝ) := Int.cast_pos.mpr huD
    have hvDR : (0 : ℝ) < (vD : ℝ) := Int.cast_pos.mpr hvD
    set uR : ℝ := (uN : ℝ) / ((uD : ℝ) * (D16 : ℝ))
    set vR : ℝ := (vN : ℝ) / ((vD : ℝ) * (D16 : ℝ))
    by_cases huv_gt : uN * vD > vN * uD
    · exfalso
      have h1 : (vN : ℝ) * (uD : ℝ) < (uN : ℝ) * (vD : ℝ) := by exact_mod_cast huv_gt
      have h2 : vR < uR := by
        dsimp [uR, vR]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · simp only [huv_gt, ↓reduceIte] at hchk
      by_cases hemp : (Ls.any (fun L => Us.any (fun U => lineLtAt U L uN uD && lineLtAt U L vN vD))) = true
      · exfalso
        rw [List.any_eq_true] at hemp
        obtain ⟨L, hLm, hUany⟩ := hemp
        rw [List.any_eq_true] at hUany
        obtain ⟨U, hUm, hlt⟩ := hUany
        simp only [Bool.and_eq_true] at hlt
        have h1 := lineLtAt_sound (hUpos U hUm) (hLpos L hLm) huD hlt.1
        have h2 := lineLtAt_sound (hUpos U hUm) (hLpos L hLm) hvD hlt.2
        have hlt_x := affLine_lt_on_seg hux hxv h1 h2
        linarith [hLs L hLm, hUs U hUm]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hmL : findDomMax Ls uN uD vN vD with
        | none => simp [hmL] at hchk
        | some Ldom =>
          cases hmU : findDomMin Us uN uD vN vD with
          | none => simp [hmL, hmU] at hchk
          | some Udom =>
            simp only [hmL, hmU] at hchk
            have ⟨hLdm, _⟩ := findDomMax_sound hmL
            have ⟨hUdm, _⟩ := findDomMin_sound hmU
            have hLdpos := hLpos Ldom hLdm
            have hUdpos := hUpos Udom hUdm
            have hLx : Ldom.evalR x ≤ y := hLs Ldom hLdm
            have hUx : y ≤ Udom.evalR x := hUs Udom hUdm
            set leU := lineLeAt Ldom Udom uN uD
            set leV := lineLeAt Ldom Udom vN vD
            by_cases hnn : (!leU && !leV) = true
            · exfalso
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnn
              have h1 := lineLeAt_false_iff_lt hnn.1
              have h2 := lineLeAt_false_iff_lt hnn.2
              have hlt_x := affLine_lt_on_seg hux hxv
                (lineLtAt_sound hUdpos hLdpos huD h1) (lineLtAt_sound hUdpos hLdpos hvD h2)
              linarith
            · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases hbb : (leU && leV) = true
              · simp only [hbb, ↓reduceIte, Bool.and_eq_true] at hchk
                exact stepHolds_on_quad hux hxv hLx hUx
                  (checkCornerQ16_sound huD hLdpos hdx hdy hlamD hchk.1.1.1)
                  (checkCornerQ16_sound huD hUdpos hdx hdy hlamD hchk.1.1.2)
                  (checkCornerQ16_sound hvD hLdpos hdx hdy hlamD hchk.1.2)
                  (checkCornerQ16_sound hvD hUdpos hdx hdy hlamD hchk.2)
              · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hchk
                cases hinter : lineIntersect Ldom Udom with
                | none => rw [hinter] at hchk; cases hchk
                | some pt =>
                  rcases pt with ⟨tN, tD⟩
                  rw [hinter] at hchk
                  have ⟨htD, hteq⟩ := lineIntersect_sound hLdpos hUdpos hinter
                  set tR : ℝ := (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
                  by_cases hleU : leU = true
                  · simp only [hleU, ↓reduceIte, Bool.and_eq_true] at hchk
                    have hleV_f : leV = false := by
                      cases h : leV
                      · rfl
                      · exfalso; exact hbb (by simp [hleU, h])
                    have hVlt : Udom.evalR vR < Ldom.evalR vR :=
                      lineLtAt_sound hUdpos hLdpos hvD (lineLeAt_false_iff_lt hleV_f)
                    have hUle : Ldom.evalR uR ≤ Udom.evalR uR := lineLeAt_sound hLdpos hUdpos huD hleU
                    have hxt : x ≤ tR := by
                      by_contra hgt; push_neg at hgt
                      -- On [tR, vR], Udom(tR) = Ldom(tR) and Udom(vR) < Ldom(vR), so at x ∈ (tR, vR], Udom(x) < Ldom(x)!
                      have hpos : 0 < vR - tR := by linarith
                      set s := (x - tR) / (vR - tR)
                      have hs0 : 0 < s := div_pos (by linarith) hpos
                      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
                      have hx_eq : x = (1 - s) * tR + s * vR := by dsimp [s]; field_simp [hpos.ne']; ring
                      have h1 : Udom.evalR x = (1 - s) * Udom.evalR tR + s * Udom.evalR vR := by
                        rw [hx_eq, affLine_evalR_comb]
                      have h2 : Ldom.evalR x = (1 - s) * Ldom.evalR tR + s * Ldom.evalR vR := by
                        rw [hx_eq, affLine_evalR_comb]
                      nlinarith
                    have hLt := checkCornerQ16_sound htD hLdpos hdx hdy hlamD hchk.2
                    have hUt : StepHolds ctx tR (Udom.evalR tR) := by rwa [← hteq]
                    exact stepHolds_on_quad hux hxt hLx hUx
                      (checkCornerQ16_sound huD hLdpos hdx hdy hlamD hchk.1.1)
                      (checkCornerQ16_sound huD hUdpos hdx hdy hlamD hchk.1.2)
                      hLt hUt
                  · simp only [hleU, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
                    have hleU_f : leU = false := by cases h : leU <;> simp_all
                    have hleV_t : leV = true := by
                      cases h : leV
                      · exfalso; exact hnn (by simp [hleU_f, h])
                      · rfl
                    have hUlt : Udom.evalR uR < Ldom.evalR uR :=
                      lineLtAt_sound hUdpos hLdpos huD (lineLeAt_false_iff_lt hleU_f)
                    have htx : tR ≤ x := by
                      by_contra hlt; push_neg at hlt
                      have hpos : 0 < tR - uR := by linarith
                      set s := (tR - x) / (tR - uR)
                      have hs0 : 0 < s := div_pos (by linarith) hpos
                      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
                      have hx_eq : x = (1 - s) * tR + s * uR := by dsimp [s]; field_simp [hpos.ne']; ring
                      have h1 : Udom.evalR x = (1 - s) * Udom.evalR tR + s * Udom.evalR uR := by
                        rw [hx_eq, affLine_evalR_comb]
                      have h2 : Ldom.evalR x = (1 - s) * Ldom.evalR tR + s * Ldom.evalR uR := by
                        rw [hx_eq, affLine_evalR_comb]
                      nlinarith
                    have hLt := checkCornerQ16_sound htD hLdpos hdx hdy hlamD hchk.1.1
                    have hUt : StepHolds ctx tR (Udom.evalR tR) := by rwa [← hteq]
                    exact stepHolds_on_quad htx hxv hLx hUx
                      hLt hUt
                      (checkCornerQ16_sound hvD hLdpos hdx hdy hlamD hchk.1.2)
                      (checkCornerQ16_sound hvD hUdpos hdx hdy hlamD hchk.2)
  | succ fuel' ih =>
    unfold checkStripQ16 at hchk
    have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
    have huDR : (0 : ℝ) < (uD : ℝ) := Int.cast_pos.mpr huD
    have hvDR : (0 : ℝ) < (vD : ℝ) := Int.cast_pos.mpr hvD
    set uR : ℝ := (uN : ℝ) / ((uD : ℝ) * (D16 : ℝ))
    set vR : ℝ := (vN : ℝ) / ((vD : ℝ) * (D16 : ℝ))
    by_cases huv_gt : uN * vD > vN * uD
    · exfalso
      have h1 : (vN : ℝ) * (uD : ℝ) < (uN : ℝ) * (vD : ℝ) := by exact_mod_cast huv_gt
      have h2 : vR < uR := by
        dsimp [uR, vR]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · simp only [huv_gt, ↓reduceIte] at hchk
      by_cases hemp : (Ls.any (fun L => Us.any (fun U => lineLtAt U L uN uD && lineLtAt U L vN vD))) = true
      · exfalso
        rw [List.any_eq_true] at hemp
        obtain ⟨L, hLm, hUany⟩ := hemp
        rw [List.any_eq_true] at hUany
        obtain ⟨U, hUm, hlt⟩ := hUany
        simp only [Bool.and_eq_true] at hlt
        have h1 := lineLtAt_sound (hUpos U hUm) (hLpos L hLm) huD hlt.1
        have h2 := lineLtAt_sound (hUpos U hUm) (hLpos L hLm) hvD hlt.2
        have hlt_x := affLine_lt_on_seg hux hxv h1 h2
        linarith [hLs L hLm, hUs U hUm]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hmL : findDomMax Ls uN uD vN vD with
        | some Ldom =>
          cases hmU : findDomMin Us uN uD vN vD with
          | some Udom =>
            -- Same base case as `fuel = 0`: delegate to `fuel = 0` check!
            have h0 : checkStripQ16 0 uN uD vN vD Ls Us ctx = true := by
              unfold checkStripQ16
              simp only [huv_gt, ↓reduceIte, hemp, Bool.false_eq_true, hmL, hmU]
              simpa only [hmL, hmU] using hchk
            -- Re-invoke `fuel = 0` via exact same lemma proof (inline or helper)
            simp only [hmL, hmU] at hchk
            have ⟨hLdm, _⟩ := findDomMax_sound hmL
            have ⟨hUdm, _⟩ := findDomMin_sound hmU
            have hLdpos := hLpos Ldom hLdm
            have hUdpos := hUpos Udom hUdm
            have hLx : Ldom.evalR x ≤ y := hLs Ldom hLdm
            have hUx : y ≤ Udom.evalR x := hUs Udom hUdm
            set leU := lineLeAt Ldom Udom uN uD
            set leV := lineLeAt Ldom Udom vN vD
            by_cases hnn : (!leU && !leV) = true
            · exfalso
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnn
              have h1 := lineLeAt_false_iff_lt hnn.1
              have h2 := lineLeAt_false_iff_lt hnn.2
              have hlt_x := affLine_lt_on_seg hux hxv
                (lineLtAt_sound hUdpos hLdpos huD h1) (lineLtAt_sound hUdpos hLdpos hvD h2)
              linarith
            · simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases hbb : (leU && leV) = true
              · simp only [hbb, ↓reduceIte, Bool.and_eq_true] at hchk
                exact stepHolds_on_quad hux hxv hLx hUx
                  (checkCornerQ16_sound huD hLdpos hdx hdy hlamD hchk.1.1.1)
                  (checkCornerQ16_sound huD hUdpos hdx hdy hlamD hchk.1.1.2)
                  (checkCornerQ16_sound hvD hLdpos hdx hdy hlamD hchk.1.2)
                  (checkCornerQ16_sound hvD hUdpos hdx hdy hlamD hchk.2)
              · simp only [hbb, Bool.false_eq_true, ↓reduceIte] at hchk
                cases hinter : lineIntersect Ldom Udom with
                | none => rw [hinter] at hchk; cases hchk
                | some pt =>
                  rcases pt with ⟨tN, tD⟩
                  rw [hinter] at hchk
                  have ⟨htD, hteq⟩ := lineIntersect_sound hLdpos hUdpos hinter
                  set tR : ℝ := (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
                  by_cases hleU : leU = true
                  · simp only [hleU, ↓reduceIte, Bool.and_eq_true] at hchk
                    have hleV_f : leV = false := by
                      cases h : leV
                      · rfl
                      · exfalso; exact hbb (by simp [hleU, h])
                    have hVlt : Udom.evalR vR < Ldom.evalR vR :=
                      lineLtAt_sound hUdpos hLdpos hvD (lineLeAt_false_iff_lt hleV_f)
                    have hxt : x ≤ tR := by
                      by_contra hgt; push_neg at hgt
                      have hpos : 0 < vR - tR := by linarith
                      set s := (x - tR) / (vR - tR)
                      have hs0 : 0 < s := div_pos (by linarith) hpos
                      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
                      have hx_eq : x = (1 - s) * tR + s * vR := by dsimp [s]; field_simp [hpos.ne']; ring
                      have h1 : Udom.evalR x = (1 - s) * Udom.evalR tR + s * Udom.evalR vR := by
                        rw [hx_eq, affLine_evalR_comb]
                      have h2 : Ldom.evalR x = (1 - s) * Ldom.evalR tR + s * Ldom.evalR vR := by
                        rw [hx_eq, affLine_evalR_comb]
                      nlinarith
                    have hLt := checkCornerQ16_sound htD hLdpos hdx hdy hlamD hchk.2
                    have hUt : StepHolds ctx tR (Udom.evalR tR) := by rwa [← hteq]
                    exact stepHolds_on_quad hux hxt hLx hUx
                      (checkCornerQ16_sound huD hLdpos hdx hdy hlamD hchk.1.1)
                      (checkCornerQ16_sound huD hUdpos hdx hdy hlamD hchk.1.2)
                      hLt hUt
                  · simp only [hleU, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
                    have hleU_f : leU = false := by cases h : leU <;> simp_all
                    have hUlt : Udom.evalR uR < Ldom.evalR uR :=
                      lineLtAt_sound hUdpos hLdpos huD (lineLeAt_false_iff_lt hleU_f)
                    have htx : tR ≤ x := by
                      by_contra hlt; push_neg at hlt
                      have hpos : 0 < tR - uR := by linarith
                      set s := (tR - x) / (tR - uR)
                      have hs0 : 0 < s := div_pos (by linarith) hpos
                      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
                      have hx_eq : x = (1 - s) * tR + s * uR := by dsimp [s]; field_simp [hpos.ne']; ring
                      have h1 : Udom.evalR x = (1 - s) * Udom.evalR tR + s * Udom.evalR uR := by
                        rw [hx_eq, affLine_evalR_comb]
                      have h2 : Ldom.evalR x = (1 - s) * Ldom.evalR tR + s * Ldom.evalR uR := by
                        rw [hx_eq, affLine_evalR_comb]
                      nlinarith
                    have hLt := checkCornerQ16_sound htD hLdpos hdx hdy hlamD hchk.1.1
                    have hUt : StepHolds ctx tR (Udom.evalR tR) := by rwa [← hteq]
                    exact stepHolds_on_quad htx hxv hLx hUx
                      hLt hUt
                      (checkCornerQ16_sound hvD hLdpos hdx hdy hlamD hchk.1.2)
                      (checkCornerQ16_sound hvD hUdpos hdx hdy hlamD hchk.2)
          | none =>
            simp only [hmL, hmU] at hchk
            cases hsp : findFirstSplit Us uN uD vN vD with
            | none => rw [hsp] at hchk; cases hchk
            | some pt =>
              rcases pt with ⟨tN, tD⟩
              rw [hsp] at hchk; simp only [Bool.and_eq_true] at hchk
              have htD := findFirstSplit_pos hUpos hsp
              by_cases hxt : x ≤ (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
              · exact ih huD htD hchk.1 hux hxt
              · exact ih htD hvD hchk.2 (le_of_not_ge hxt) hxv
        | none =>
          simp only [hmL] at hchk
          cases hspL : findFirstSplit Ls uN uD vN vD with
          | some pt =>
            rcases pt with ⟨tN, tD⟩
            rw [hspL] at hchk; simp only [Bool.and_eq_true] at hchk
            have htD := findFirstSplit_pos hLpos hspL
            by_cases hxt : x ≤ (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
            · exact ih huD htD hchk.1 hux hxt
            · exact ih htD hvD hchk.2 (le_of_not_ge hxt) hxv
          | none =>
            rw [hspL] at hchk
            cases hspU : findFirstSplit Us uN uD vN vD with
            | none => rw [hspU] at hchk; cases hchk
            | some pt =>
              rcases pt with ⟨tN, tD⟩
              rw [hspU] at hchk; simp only [Bool.and_eq_true] at hchk
              have htD := findFirstSplit_pos hUpos hspU
              by_cases hxt : x ≤ (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
              · exact ih huD htD hchk.1 hux hxt
              · exact ih htD hvD hchk.2 (le_of_not_ge hxt) hxv

/-! ## Section 3: Empty-Strip Checker & Unified 1D/2D Monotone-Reduced Half-Block Verifier -/

/-- Pure-`Int` check that a 2D strip `{x ∈ [u, v], ∀ L ∈ Ls, L(x) ≤ y, ∀ U ∈ Us, y ≤ U(x)}` is EMPTY. -/
def checkEmptyStrip (fuel : Nat) (uN uD vN vD : Int) (Ls Us : List AffLine) : Bool :=
  if uN * vD > vN * uD then true
  else if Ls.any (fun L => Us.any (fun U => lineLtAt U L uN uD && lineLtAt U L vN vD)) then true
  else
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let sp := match findFirstSplit Ls uN uD vN vD with
        | some pt => some pt
        | none => findFirstSplit Us uN uD vN vD
      match sp with
      | none => false
      | some (tN, tD) =>
        checkEmptyStrip fuel' uN uD tN tD Ls Us && checkEmptyStrip fuel' tN tD vN vD Ls Us

theorem checkEmptyStrip_sound {fuel : Nat} {uN uD vN vD : Int} {Ls Us : List AffLine}
    (huD : 0 < uD) (hvD : 0 < vD)
    (hLpos : ∀ L ∈ Ls, 0 < L.aD) (hUpos : ∀ U ∈ Us, 0 < U.aD)
    (hchk : checkEmptyStrip fuel uN uD vN vD Ls Us = true)
    {x y : ℝ}
    (hux : (uN : ℝ) / ((uD : ℝ) * (D16 : ℝ)) ≤ x)
    (hxv : x ≤ (vN : ℝ) / ((vD : ℝ) * (D16 : ℝ)))
    (hLs : ∀ L ∈ Ls, L.evalR x ≤ y)
    (hUs : ∀ U ∈ Us, y ≤ U.evalR x) :
    False := by
  induction fuel generalizing uN uD vN vD with
  | zero =>
    unfold checkEmptyStrip at hchk
    have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
    have huDR : (0 : ℝ) < (uD : ℝ) := Int.cast_pos.mpr huD
    have hvDR : (0 : ℝ) < (vD : ℝ) := Int.cast_pos.mpr hvD
    by_cases huv_gt : uN * vD > vN * uD
    · have h1 : (vN : ℝ) * (uD : ℝ) < (uN : ℝ) * (vD : ℝ) := by exact_mod_cast huv_gt
      have h2 : (vN : ℝ) / ((vD : ℝ) * (D16 : ℝ)) < (uN : ℝ) / ((uD : ℝ) * (D16 : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · simp only [huv_gt, ↓reduceIte] at hchk
      by_cases hemp : (Ls.any (fun L => Us.any (fun U => lineLtAt U L uN uD && lineLtAt U L vN vD))) = true
      · rw [List.any_eq_true] at hemp
        obtain ⟨L, hLm, hUany⟩ := hemp
        rw [List.any_eq_true] at hUany
        obtain ⟨U, hUm, hlt⟩ := hUany
        simp only [Bool.and_eq_true] at hlt
        have hlt_x := affLine_lt_on_seg hux hxv
          (lineLtAt_sound (hUpos U hUm) (hLpos L hLm) huD hlt.1)
          (lineLtAt_sound (hUpos U hUm) (hLpos L hLm) hvD hlt.2)
        linarith [hLs L hLm, hUs U hUm]
      · simp [hemp] at hchk
  | succ fuel' ih =>
    unfold checkEmptyStrip at hchk
    have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
    have huDR : (0 : ℝ) < (uD : ℝ) := Int.cast_pos.mpr huD
    have hvDR : (0 : ℝ) < (vD : ℝ) := Int.cast_pos.mpr hvD
    by_cases huv_gt : uN * vD > vN * uD
    · have h1 : (vN : ℝ) * (uD : ℝ) < (uN : ℝ) * (vD : ℝ) := by exact_mod_cast huv_gt
      have h2 : (vN : ℝ) / ((vD : ℝ) * (D16 : ℝ)) < (uN : ℝ) / ((uD : ℝ) * (D16 : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · simp only [huv_gt, ↓reduceIte] at hchk
      by_cases hemp : (Ls.any (fun L => Us.any (fun U => lineLtAt U L uN uD && lineLtAt U L vN vD))) = true
      · rw [List.any_eq_true] at hemp
        obtain ⟨L, hLm, hUany⟩ := hemp
        rw [List.any_eq_true] at hUany
        obtain ⟨U, hUm, hlt⟩ := hUany
        simp only [Bool.and_eq_true] at hlt
        have hlt_x := affLine_lt_on_seg hux hxv
          (lineLtAt_sound (hUpos U hUm) (hLpos L hLm) huD hlt.1)
          (lineLtAt_sound (hUpos U hUm) (hLpos L hLm) hvD hlt.2)
        linarith [hLs L hLm, hUs U hUm]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hspL : findFirstSplit Ls uN uD vN vD with
        | some pt =>
          rcases pt with ⟨tN, tD⟩
          rw [hspL] at hchk; simp only [Bool.and_eq_true] at hchk
          have htD := findFirstSplit_pos hLpos hspL
          by_cases hxt : x ≤ (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
          · exact ih huD htD hchk.1 hux hxt
          · exact ih htD hvD hchk.2 (le_of_not_ge hxt) hxv
        | none =>
          rw [hspL] at hchk
          cases hspU : findFirstSplit Us uN uD vN vD with
          | none => rw [hspU] at hchk; cases hchk
          | some pt =>
            rcases pt with ⟨tN, tD⟩
            rw [hspU] at hchk; simp only [Bool.and_eq_true] at hchk
            have htD := findFirstSplit_pos hUpos hspU
            by_cases hxt : x ≤ (tN : ℝ) / ((tD : ℝ) * (D16 : ℝ))
            · exact ih huD htD hchk.1 hux hxt
            · exact ih htD hvD hchk.2 (le_of_not_ge hxt) hxv

/-- Strictly sorted integer array check (`a.size ≥ 2` and `a[i] < a[i+1]`). -/
def checkStrictSorted (a : Array Int) : Bool :=
  decide (2 ≤ a.size) &&
  (List.range (a.size - 1)).all (fun i => decide (a.getD i 0 < a.getD (i + 1) 0))

theorem find_bracket_of_strictSorted {a : Array Int} (hs : checkStrictSorted a = true)
    {x : ℝ}
    (hlo : (a.getD 0 0 : ℝ) / (D16 : ℝ) ≤ x)
    (hhi : x ≤ (a.getD (a.size - 1) 0 : ℝ) / (D16 : ℝ)) :
    ∃ i, i < a.size - 1 ∧
      (a.getD i 0 : ℝ) / (D16 : ℝ) ≤ x ∧
      x ≤ (a.getD (i + 1) 0 : ℝ) / (D16 : ℝ) := by
  unfold checkStrictSorted at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs
  have hge2 : 2 ≤ a.size := hs.1
  -- Induction on `n` proving: if `x ≤ a[n]/D16` and `1 ≤ n < a.size`, then bracket exists in `< n`
  have aux : ∀ n, 1 ≤ n → n < a.size → x ≤ (a.getD n 0 : ℝ) / (D16 : ℝ) →
      ∃ i, i < n ∧ (a.getD i 0 : ℝ) / (D16 : ℝ) ≤ x ∧ x ≤ (a.getD (i + 1) 0 : ℝ) / (D16 : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hks hxk
      cases k with
      | zero => exact ⟨0, by omega, hlo, hxk⟩
      | succ k' =>
        by_cases hmid : x ≤ (a.getD (k' + 1) 0 : ℝ) / (D16 : ℝ)
        · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) (by omega) hmid
          exact ⟨i, by omega, h1, h2⟩
        · exact ⟨k' + 1, by omega, le_of_not_ge hmid, hxk⟩
  obtain ⟨i, hi, h1, h2⟩ := aux (a.size - 1) (by omega) (by omega) hhi
  exact ⟨i, hi, h1, h2⟩

theorem strictSorted_lt {a : Array Int} (hs : checkStrictSorted a = true)
    {i : Nat} (hi : i < a.size - 1) :
    a.getD i 0 < a.getD (i + 1) 0 := by
  unfold checkStrictSorted at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs
  exact hs.2 i hi

/-- Single Bellman DP layer `t`: shared sorted `X` knots, sorted `Z` bin edges (`K = Z.size - 1`),
    and `Y` array of size `K` where `Y[r] = none` means bin `r` is provably empty and
    `Y[r] = some yr` holds Q16 PWL values at every knot of `X`. -/
structure BellmanLayer where
  X : Array Int
  Z : Array Int
  Y : Array (Option (Array Int))
  deriving Repr

/-- Exact specification of one Bellman step `t` inside a half-block of length `len`:
    - `lStep` (`aD > 0`): lower bound `P_{t+1} ≥ lStep(P_t)` (HKZ-tail / boundary step)
    - `uStep` (`aD > 0`): upper bound `P_{t+1} ≤ uStep(P_t)` (HKZ upper step)
    - `lov16`: Lovász step (`z_t ≥ z_{t-1} - lov16/D16`; ignored if `enforceLov = false`)
    - `usePsi`: whether `t` is included in the suffix `jStart` objective sum
    - `lamN, lamD`: optional linear boundary tilt `+ (lamN / lamD) * z_t` (`0` for interior steps!) -/
structure BellmanStepSpec where
  lStep      : AffLine
  uStep      : AffLine
  enforceLov : Bool
  lov16      : Int
  usePsi     : Bool
  lamN       : Int
  lamD       : Int
  deriving Repr

/-- Check one `r`-bin inside `checkTransition` (top-level helper for clean induction!). -/
private def checkTransitionBin (sh16 : Int) (spec : BellmanStepSpec) (cur nxt : BellmanLayer)
    (Kn r : Nat) (rAbove : Option Nat) (yrOpt : Option (Array Int)) : Bool :=
  let zCurLo := cur.Z.getD r 0
  let lovLb := zCurLo - spec.lov16
  let lovNextOpt : Option Int := rAbove.map (fun ra => cur.Z.getD ra 0 - spec.lov16)
  match yrOpt with
  | none =>
    (List.range Kn).all fun rp =>
      match nxt.Y.getD rp none with
      | none => true
      | some _ =>
        let z0 := nxt.Z.getD rp 0
        let z1 := nxt.Z.getD (rp + 1) 0
        if spec.enforceLov && z1 < lovLb then true
        else
          let cLo := if spec.enforceLov then max lovLb z0 else z0
          (List.range (cur.X.size - 1)).all fun i =>
            let x0 := cur.X.getD i 0
            let x1 := cur.X.getD (i + 1) 0
            (List.range (nxt.X.size - 1)).all fun j =>
              let y0 := nxt.X.getD j 0
              let y1 := nxt.X.getD (j + 1) 0
              checkEmptyStrip 6 x0 1 x1 1
                [⟨0, 1, y0⟩, ⟨1, 1, cLo⟩, spec.lStep]
                [⟨0, 1, y1⟩, ⟨1, 1, z1⟩, spec.uStep]
  | some yr =>
    if !(decide (yr.size = cur.X.size)) then false
    else
      let monoOk := match rAbove with
        | none => true
        | some ra =>
          match cur.Y.getD ra none with
          | none => false
          | some yra =>
            decide (yra.size = cur.X.size) &&
            (List.range cur.X.size).all (fun i => decide (yra.getD i 0 ≤ yr.getD i 0))
      if !monoOk then false
      else
        (List.range Kn).all fun rp =>
          match nxt.Y.getD rp none with
          | none => true
          | some ynp =>
            if !(decide (ynp.size = nxt.X.size)) then false
            else
              let z0 := nxt.Z.getD rp 0
              let z1 := nxt.Z.getD (rp + 1) 0
              if spec.enforceLov && z1 < lovLb then true
              else if spec.enforceLov && (match lovNextOpt with | some ln => decide (ln ≤ z0) | none => false) then
                true
              else
                let cLo := if spec.enforceLov then max lovLb z0 else z0
                (List.range (cur.X.size - 1)).all fun i =>
                  let x0 := cur.X.getD i 0
                  let x1 := cur.X.getD (i + 1) 0
                  let yc0 := yr.getD i 0
                  let yc1 := yr.getD (i + 1) 0
                  (List.range (nxt.X.size - 1)).all fun j =>
                    let y0 := nxt.X.getD j 0
                    let y1 := nxt.X.getD (j + 1) 0
                    if y1 < x0 + cLo || x1 + z1 < y0 then true
                    else
                      let ctx : StepCtx := ⟨sh16, spec.lamN, spec.lamD,
                        x0, x1, yc0, yc1, y0, y1, ynp.getD j 0, ynp.getD (j + 1) 0, spec.usePsi⟩
                      checkStripQ16 6 x0 1 x1 1
                        [⟨0, 1, y0⟩, ⟨1, 1, cLo⟩, spec.lStep]
                        [⟨0, 1, y1⟩, ⟨1, 1, z1⟩, spec.uStep] ctx

private def checkTransitionLoopR (sh16 : Int) (spec : BellmanStepSpec) (cur nxt : BellmanLayer)
    (Kn : Nat) : Nat → Option Nat → Bool
  | 0, _ => true
  | rem' + 1, rAbove =>
    let r := rem'
    let yrOpt := cur.Y.getD r none
    if !checkTransitionBin sh16 spec cur nxt Kn r rAbove yrOpt then false
    else
      let nextAbove := match yrOpt with | some _ => some r | none => rAbove
      checkTransitionLoopR sh16 spec cur nxt Kn rem' nextAbove

/-- Check a single transition from layer `cur` to layer `nxt` under `spec` using monotone-reduced `z`-bins! -/
def checkTransition (sh16 : Int) (spec : BellmanStepSpec) (cur nxt : BellmanLayer) : Bool :=
  if !(checkStrictSorted cur.X && checkStrictSorted cur.Z &&
       checkStrictSorted nxt.X && checkStrictSorted nxt.Z) then false
  else
    let Kc := cur.Z.size - 1
    let Kn := nxt.Z.size - 1
    if !(decide (cur.Y.size = Kc) && decide (nxt.Y.size = Kn)) then false
    else if !(decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) then false
    else checkTransitionLoopR sh16 spec cur nxt Kn Kc none

/-- Real PWL evaluation on layer `L` at bin `r` and point `x` (given `L.Y[r] = some yr`, bracket `i`). -/
def LayerHolds (L : BellmanLayer) (r : Nat) (x val : ℝ) : Prop :=
  ∃ yr, L.Y.getD r none = some yr ∧
    ∀ i, i < L.X.size - 1 →
      (L.X.getD i 0 : ℝ) / (D16 : ℝ) ≤ x →
      x ≤ (L.X.getD (i + 1) 0 : ℝ) / (D16 : ℝ) →
      val ≤ evalSegR (L.X.getD i 0) (L.X.getD (i + 1) 0) (yr.getD i 0) (yr.getD (i + 1) 0) x

private theorem checkTransition_loopR_sound
    {sh16 : Int} {spec : BellmanStepSpec} {cur nxt : BellmanLayer}
    (hXs : checkStrictSorted cur.X = true) (hZs : checkStrictSorted cur.Z = true)
    (hXns : checkStrictSorted nxt.X = true) (hZns : checkStrictSorted nxt.Z = true)
    (hYc : cur.Y.size = cur.Z.size - 1) (hYn : nxt.Y.size = nxt.Z.size - 1)
    (hlD : 0 < spec.lStep.aD) (huD : 0 < spec.uStep.aD) (hlamD : 0 < spec.lamD)
    {x y tailVal : ℝ}
    (hxLo : (cur.X.getD 0 0 : ℝ) / (D16 : ℝ) ≤ x)
    (hxHi : x ≤ (cur.X.getD (cur.X.size - 1) 0 : ℝ) / (D16 : ℝ))
    (hyLo : (nxt.X.getD 0 0 : ℝ) / (D16 : ℝ) ≤ y)
    (hyHi : y ≤ (nxt.X.getD (nxt.X.size - 1) 0 : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    {rp : Nat} (hrp : rp < nxt.Z.size - 1)
    (hz0 : (nxt.Z.getD rp 0 : ℝ) / (D16 : ℝ) ≤ y - x)
    (hz1 : y - x ≤ (nxt.Z.getD (rp + 1) 0 : ℝ) / (D16 : ℝ))
    (hnxt : LayerHolds nxt rp y tailVal) :
    let stepVal :=
      (if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
      ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal
    ∀ (rem : Nat) (rAbove : Option Nat),
      rem ≤ cur.Z.size - 1 →
      (match rAbove with
       | none => True
       | some ra =>
         ra < cur.Z.size - 1 ∧
         (spec.enforceLov = true → (cur.Z.getD ra 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x →
           LayerHolds cur ra x stepVal) ∧
         (spec.enforceLov = false → LayerHolds cur ra x stepVal)) →
      checkTransitionLoopR sh16 spec cur nxt (nxt.Z.size - 1) rem rAbove = true →
      ∀ r, r < rem →
        (spec.enforceLov = true → (cur.Z.getD r 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x →
          LayerHolds cur r x stepVal) ∧
        (spec.enforceLov = false → LayerHolds cur r x stepVal) := by
  intro stepVal rem
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; norm_num
  -- Extract bracket `j` for `y` in `nxt.X` and `ynp` from `hnxt`
  obtain ⟨ynp, hynp_eq, hynp_le⟩ := hnxt
  obtain ⟨j, hj, hjLo, hjHi⟩ := find_bracket_of_strictSorted hXns hyLo hyHi
  have hdy : nxt.X.getD j 0 < nxt.X.getD (j + 1) 0 := strictSorted_lt hXns hj
  have htail_j := hynp_le j hj hjLo hjHi
  -- Helper: check single `(i, j)` cell against `yr`
  have hcell_ok : ∀ (yr : Array Int) (cLo : Int),
      (cLo : ℝ) / (D16 : ℝ) ≤ y - x →
      (∀ i < cur.X.size - 1,
        let x0 := cur.X.getD i 0
        let x1 := cur.X.getD (i + 1) 0
        let y0 := nxt.X.getD j 0
        let y1 := nxt.X.getD (j + 1) 0
        (y1 < x0 + cLo || x1 + nxt.Z.getD (rp + 1) 0 < y0) = true ∨
        checkStripQ16 6 x0 1 x1 1
          [⟨0, 1, y0⟩, ⟨1, 1, cLo⟩, spec.lStep]
          [⟨0, 1, y1⟩, ⟨1, 1, nxt.Z.getD (rp + 1) 0⟩, spec.uStep]
          ⟨sh16, spec.lamN, spec.lamD, x0, x1, yr.getD i 0, yr.getD (i + 1) 0,
           y0, y1, ynp.getD j 0, ynp.getD (j + 1) 0, spec.usePsi⟩ = true) →
      ∀ i, i < cur.X.size - 1 →
        (cur.X.getD i 0 : ℝ) / (D16 : ℝ) ≤ x →
        x ≤ (cur.X.getD (i + 1) 0 : ℝ) / (D16 : ℝ) →
        stepVal ≤ evalSegR (cur.X.getD i 0) (cur.X.getD (i + 1) 0) (yr.getD i 0) (yr.getD (i + 1) 0) x := by
    intro yr cLo hcLo hall i hi hiLo hiHi
    have hdx : cur.X.getD i 0 < cur.X.getD (i + 1) 0 := strictSorted_lt hXs hi
    rcases hall i hi with hskip | hstrip
    · exfalso
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      rcases hskip with h1 | h2
      · have h1R : (nxt.X.getD (j + 1) 0 : ℝ) / (D16 : ℝ) <
            (cur.X.getD i 0 : ℝ) / (D16 : ℝ) + (cLo : ℝ) / (D16 : ℝ) := by
          rw [← add_div]; exact div_lt_div_of_pos_right (by exact_mod_cast h1) hD16
        linarith
      · have h2R : (cur.X.getD (i + 1) 0 : ℝ) / (D16 : ℝ) + (nxt.Z.getD (rp + 1) 0 : ℝ) / (D16 : ℝ) <
            (nxt.X.getD j 0 : ℝ) / (D16 : ℝ) := by
          rw [← add_div]; exact div_lt_div_of_pos_right (by exact_mod_cast h2) hD16
        linarith
    · have hst := checkStripQ16_sound (by omega) (by omega)
        (by intro L hL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; rcases hL with rfl | rfl | rfl <;> first | (dsimp; omega) | omega)
        (by intro U hU; simp only [List.mem_cons, List.not_mem_nil, or_false] at hU; rcases hU with rfl | rfl | rfl <;> first | (dsimp; omega) | omega)
        hdx hdy hlamD hstrip
        (by simpa using hiLo) (by simpa using hiHi)
        (by
          intro L hL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl
          · unfold AffLine.evalR; simpa using hjLo
          · unfold AffLine.evalR; simp only [Int.cast_one, one_mul, div_one]; linarith
          · exact hl_xy)
        (by
          intro U hU; simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
          rcases hU with rfl | rfl | rfl
          · unfold AffLine.evalR; simpa using hjHi
          · unfold AffLine.evalR; simp only [Int.cast_one, one_mul, div_one]; linarith
          · exact hu_xy)
      unfold StepHolds at hst
      dsimp only [stepVal]
      linarith
  -- Induction on `rem`
  induction rem with
  | zero => intro _ _ _ _ r hr; omega
  | succ r0 ih =>
    intro rAbove hrem hrAbove hloop r hr
    unfold checkTransitionLoopR at hloop
    dsimp only at hloop
    by_cases hcb : checkTransitionBin sh16 spec cur nxt (nxt.Z.size - 1) r0 rAbove (cur.Y.getD r0 none) = false
    · simp only [hcb, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hloop
    · have hcb_t : checkTransitionBin sh16 spec cur nxt (nxt.Z.size - 1) r0 rAbove (cur.Y.getD r0 none) = true := by
        cases h : checkTransitionBin sh16 spec cur nxt (nxt.Z.size - 1) r0 rAbove (cur.Y.getD r0 none)
        · exact absurd h hcb
        · rfl
      simp only [hcb_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
      -- First prove `r0` itself satisfies the postcondition!
      have hr0_post :
          (spec.enforceLov = true → (cur.Z.getD r0 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x →
            LayerHolds cur r0 x stepVal) ∧
          (spec.enforceLov = false → LayerHolds cur r0 x stepVal) := by
        have hcore : (spec.enforceLov = true → (cur.Z.getD r0 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) →
            LayerHolds cur r0 x stepVal := by
          intro hlov_cond
          unfold checkTransitionBin at hcb_t
          cases hyr : cur.Y.getD r0 none with
          | none =>
            exfalso
            rw [hyr] at hcb_t
            simp only [List.all_eq_true, List.mem_range] at hcb_t
            have hrp_chk := hcb_t rp hrp
            rw [hynp_eq] at hrp_chk; dsimp only at hrp_chk
            have hskip_f : (spec.enforceLov && decide (nxt.Z.getD (rp + 1) 0 < cur.Z.getD r0 0 - spec.lov16)) = false := by
              cases he : spec.enforceLov
              · rfl
              · have hl := hlov_cond he
                have h1 : ((cur.Z.getD r0 0 - spec.lov16 : Int) : ℝ) / (D16 : ℝ) ≤ (nxt.Z.getD (rp + 1) 0 : ℝ) / (D16 : ℝ) := by
                  push_cast; exact hl.trans hz1
                have h2 : cur.Z.getD r0 0 - spec.lov16 ≤ nxt.Z.getD (rp + 1) 0 := by
                  have := (div_le_div_iff_of_pos_right hD16).mp h1; exact_mod_cast this
                simp only [Bool.true_and, decide_eq_false_iff_not]; omega
            simp only [hskip_f, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hrp_chk
            obtain ⟨i, hi, hiLo, hiHi⟩ := find_bracket_of_strictSorted hXs hxLo hxHi
            have hemp := hrp_chk i hi j hj
            have hcLo : ((if spec.enforceLov then max (cur.Z.getD r0 0 - spec.lov16) (nxt.Z.getD rp 0)
                          else nxt.Z.getD rp 0 : Int) : ℝ) / (D16 : ℝ) ≤ y - x := by
              cases he : spec.enforceLov
              · simpa [he] using hz0
              · simp only [↓reduceIte]
                by_cases hm : cur.Z.getD r0 0 - spec.lov16 ≤ nxt.Z.getD rp 0
                · rw [max_eq_right hm]; exact hz0
                · rw [max_eq_left (by omega)]; push_cast; exact hlov_cond he
            exact checkEmptyStrip_sound (by omega) (by omega)
              (by intro L hL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; rcases hL with rfl | rfl | rfl <;> first | (dsimp; omega) | omega)
              (by intro U hU; simp only [List.mem_cons, List.not_mem_nil, or_false] at hU; rcases hU with rfl | rfl | rfl <;> first | (dsimp; omega) | omega)
              hemp (by simpa using hiLo) (by simpa using hiHi)
              (by
                intro L hL; simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
                rcases hL with rfl | rfl | rfl
                · unfold AffLine.evalR; simpa using hjLo
                · unfold AffLine.evalR; simp only [Int.cast_one, one_mul, div_one]; linarith
                · exact hl_xy)
              (by
                intro U hU; simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
                rcases hU with rfl | rfl | rfl
                · unfold AffLine.evalR; simpa using hjHi
                · unfold AffLine.evalR; simp only [Int.cast_one, one_mul, div_one]; linarith
                · exact hu_xy)
          | some yr =>
            rw [hyr] at hcb_t
            by_cases hsz : yr.size = cur.X.size
            · simp only [hsz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcb_t
              -- Split `monoOk` and `rp` loop
              set monoOk := match rAbove with
                | none => true
                | some ra => match cur.Y.getD ra none with
                  | none => false
                  | some yra => decide (yra.size = cur.X.size) &&
                    (List.range cur.X.size).all (fun i => decide (yra.getD i 0 ≤ yr.getD i 0))
              by_cases hmo : monoOk = false
              · simp only [hmo, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hcb_t
              · have hmo_t : monoOk = true := by cases h : monoOk <;> simp_all
                simp only [hmo_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hcb_t
                have hrp_chk := hcb_t rp hrp
                rw [hynp_eq] at hrp_chk; dsimp only at hrp_chk
                by_cases hnsz : ynp.size = nxt.X.size
                · simp only [hnsz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrp_chk
                  have hskip1_f : (spec.enforceLov && decide (nxt.Z.getD (rp + 1) 0 < cur.Z.getD r0 0 - spec.lov16)) = false := by
                    cases he : spec.enforceLov
                    · rfl
                    · have hl := hlov_cond he
                      have h1 : ((cur.Z.getD r0 0 - spec.lov16 : Int) : ℝ) / (D16 : ℝ) ≤ (nxt.Z.getD (rp + 1) 0 : ℝ) / (D16 : ℝ) := by
                        push_cast; exact hl.trans hz1
                      have h2 : cur.Z.getD r0 0 - spec.lov16 ≤ nxt.Z.getD (rp + 1) 0 := by
                        have := (div_le_div_iff_of_pos_right hD16).mp h1; exact_mod_cast this
                      simp only [Bool.true_and, decide_eq_false_iff_not]; omega
                  simp only [hskip1_f, Bool.false_eq_true, ↓reduceIte] at hrp_chk
                  by_cases hskip2 : (spec.enforceLov && (match rAbove.map (fun ra => cur.Z.getD ra 0 - spec.lov16) with
                      | some ln => decide (ln ≤ nxt.Z.getD rp 0) | none => false)) = true
                  · -- Covered by `rAbove` + checked knot monotonicity!
                    simp only [Bool.and_eq_true] at hskip2
                    cases hra : rAbove with
                    | none =>
                      simp only [hra, Option.map_none, Bool.false_eq_true] at hskip2
                      exact hskip2.2.elim
                    | some ra =>
                      dsimp only [monoOk] at hmo_t
                      rw [hra] at hskip2 hrAbove hmo_t
                      dsimp only at hrAbove hmo_t
                      simp only [Option.map_some, decide_eq_true_eq] at hskip2
                      have hra_lov : (cur.Z.getD ra 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x := by
                        have hleR : ((cur.Z.getD ra 0 - spec.lov16 : Int) : ℝ) / (D16 : ℝ) ≤
                            (nxt.Z.getD rp 0 : ℝ) / (D16 : ℝ) :=
                          div_le_div_of_nonneg_right (Int.cast_le.mpr hskip2.2) hD16.le
                        push_cast at hleR
                        exact hleR.trans hz0
                      have hLH_ra := hrAbove.2.1 hskip2.1 hra_lov
                      obtain ⟨yra, hyra_eq, hyra_le⟩ := hLH_ra
                      rw [hyra_eq] at hmo_t
                      dsimp only at hmo_t
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hmo_t
                      refine ⟨yr, hyr, fun i hi hiLo hiHi => ?_⟩
                      have hstep_ra := hyra_le i hi hiLo hiHi
                      have hmono_seg := evalSegR_mono_y (strictSorted_lt hXs hi) hiLo hiHi
                        (hmo_t.2 i (by omega)) (hmo_t.2 (i + 1) (by omega))
                      exact hstep_ra.trans hmono_seg
                  · -- Directly verified by `checkStripQ16`!
                    have hskip2_f : (spec.enforceLov && (match rAbove.map (fun ra => cur.Z.getD ra 0 - spec.lov16) with
                        | some ln => decide (ln ≤ nxt.Z.getD rp 0) | none => false)) = false := by
                      cases h : (spec.enforceLov && (match rAbove.map (fun ra => cur.Z.getD ra 0 - spec.lov16) with
                        | some ln => decide (ln ≤ nxt.Z.getD rp 0) | none => false))
                      · rfl
                      · exact absurd h hskip2
                    simp only [hskip2_f, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hrp_chk
                    have hcLo : ((if spec.enforceLov then max (cur.Z.getD r0 0 - spec.lov16) (nxt.Z.getD rp 0)
                                  else nxt.Z.getD rp 0 : Int) : ℝ) / (D16 : ℝ) ≤ y - x := by
                      cases he : spec.enforceLov
                      · simpa [he] using hz0
                      · simp only [↓reduceIte]
                        by_cases hm : cur.Z.getD r0 0 - spec.lov16 ≤ nxt.Z.getD rp 0
                        · rw [max_eq_right hm]; exact hz0
                        · rw [max_eq_left (by omega)]; push_cast; exact hlov_cond he
                    refine ⟨yr, hyr, hcell_ok yr _ hcLo fun i hi => ?_⟩
                    have hci := hrp_chk i hi j hj
                    by_cases hs : (decide (nxt.X.getD (j + 1) 0 < cur.X.getD i 0 +
                        (if spec.enforceLov then max (cur.Z.getD r0 0 - spec.lov16) (nxt.Z.getD rp 0) else nxt.Z.getD rp 0)) ||
                        decide (cur.X.getD (i + 1) 0 + nxt.Z.getD (rp + 1) 0 < nxt.X.getD j 0)) = true
                    · exact Or.inl hs
                    · have hsf : (decide (nxt.X.getD (j + 1) 0 < cur.X.getD i 0 +
                          (if spec.enforceLov then max (cur.Z.getD r0 0 - spec.lov16) (nxt.Z.getD rp 0) else nxt.Z.getD rp 0)) ||
                          decide (cur.X.getD (i + 1) 0 + nxt.Z.getD (rp + 1) 0 < nxt.X.getD j 0)) = false := by
                        cases h : (decide (nxt.X.getD (j + 1) 0 < cur.X.getD i 0 +
                          (if spec.enforceLov then max (cur.Z.getD r0 0 - spec.lov16) (nxt.Z.getD rp 0) else nxt.Z.getD rp 0)) ||
                          decide (cur.X.getD (i + 1) 0 + nxt.Z.getD (rp + 1) 0 < nxt.X.getD j 0))
                        · rfl
                        · exact absurd h hs
                      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hci
                      exact Or.inr hci
                · simp only [hnsz, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hrp_chk
            · simp only [hsz, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hcb_t
        exact ⟨fun he hl => hcore (fun _ => hl), fun hne => hcore (fun he => by rw [he] at hne; cases hne)⟩
      -- Now dispatch `r = r0` vs `r < r0` via IH!
      by_cases hrr0 : r = r0
      · subst hrr0; exact hr0_post
      · have hlt : r < r0 := by omega
        have hnext_inv : match (match cur.Y.getD r0 none with | some _ => some r0 | none => rAbove) with
            | none => True
            | some ra =>
              ra < cur.Z.size - 1 ∧
              (spec.enforceLov = true → (cur.Z.getD ra 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x →
                LayerHolds cur ra x stepVal) ∧
              (spec.enforceLov = false → LayerHolds cur ra x stepVal) := by
          cases hyr : cur.Y.getD r0 none with
          | none => exact hrAbove
          | some _ => exact ⟨by omega, hr0_post.1, hr0_post.2⟩
        exact ih _ (by omega) hnext_inv hloop r hlt

/-- Clean public transition soundness theorem: if `checkTransition = true` and `(y, tailVal)` satisfies
    `LayerHolds nxt rp`, then `(x, stepVal)` satisfies `LayerHolds cur r`! -/
theorem checkTransition_sound {sh16 : Int} {spec : BellmanStepSpec} {cur nxt : BellmanLayer}
    (hchk : checkTransition sh16 spec cur nxt = true)
    {x y tailVal : ℝ}
    (hxLo : (cur.X.getD 0 0 : ℝ) / (D16 : ℝ) ≤ x)
    (hxHi : x ≤ (cur.X.getD (cur.X.size - 1) 0 : ℝ) / (D16 : ℝ))
    (hyLo : (nxt.X.getD 0 0 : ℝ) / (D16 : ℝ) ≤ y)
    (hyHi : y ≤ (nxt.X.getD (nxt.X.size - 1) 0 : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    {r rp : Nat} (hr : r < cur.Z.size - 1) (hrp : rp < nxt.Z.size - 1)
    (hz0 : (nxt.Z.getD rp 0 : ℝ) / (D16 : ℝ) ≤ y - x)
    (hz1 : y - x ≤ (nxt.Z.getD (rp + 1) 0 : ℝ) / (D16 : ℝ))
    (hlov : spec.enforceLov = true → (cur.Z.getD r 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x)
    (hnxt : LayerHolds nxt rp y tailVal) :
    LayerHolds cur r x
      ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
       ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x) + tailVal) := by
  unfold checkTransition at hchk
  by_cases hsort : (checkStrictSorted cur.X && checkStrictSorted cur.Z &&
      checkStrictSorted nxt.X && checkStrictSorted nxt.Z) = false
  · simp [hsort] at hchk
  · have hsort_t : (checkStrictSorted cur.X && checkStrictSorted cur.Z &&
        checkStrictSorted nxt.X && checkStrictSorted nxt.Z) = true := by
      cases h : (checkStrictSorted cur.X && checkStrictSorted cur.Z &&
        checkStrictSorted nxt.X && checkStrictSorted nxt.Z) <;> simp_all
    simp only [hsort_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true] at hsort_t
    by_cases hsz : (decide (cur.Y.size = cur.Z.size - 1) && decide (nxt.Y.size = nxt.Z.size - 1)) = false
    · simp [hsz] at hchk
    · have hsz_t : (decide (cur.Y.size = cur.Z.size - 1) && decide (nxt.Y.size = nxt.Z.size - 1)) = true := by
        cases h : (decide (cur.Y.size = cur.Z.size - 1) && decide (nxt.Y.size = nxt.Z.size - 1)) <;> simp_all
      simp only [hsz_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz_t
      by_cases hpos : (decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) = false
      · simp [hpos] at hchk
      · have hpos_t : (decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) = true := by
          cases h : (decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) <;> simp_all
        simp only [hpos_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_t
        have hmain := checkTransition_loopR_sound
          hsort_t.1.1.1 hsort_t.1.1.2 hsort_t.1.2 hsort_t.2 hsz_t.1 hsz_t.2
          hpos_t.1.1 hpos_t.1.2 hpos_t.2 hxLo hxHi hyLo hyHi hl_xy hu_xy hrp hz0 hz1 hnxt
          (cur.Z.size - 1) none (le_refl _) trivial hchk r hr
        cases he : spec.enforceLov
        · exact hmain.2 he
        · exact hmain.1 he (hlov he)

/-- Check base layer `last` (`t = len - 1`, where `P_len ∈ [pEndLo, pEndHi]`) by re-using `checkStripQ16`
    with `yn0 = yn1 = 0`! Works uniformly for fixed `P_s = 0` (`pEndLo = pEndHi = 0` via tiny `[0, 1]` dummy segment)
    and interval `P_m ∈ [pmLo, pmHi]` (`pEndLo < pEndHi`)! -/
def checkBaseLayer (sh16 pEndLo pEndHi : Int) (spec : BellmanStepSpec) (base : BellmanLayer) : Bool :=
  if !(checkStrictSorted base.X && checkStrictSorted base.Z) then false
  else
    let Kb := base.Z.size - 1
    if !(decide (base.Y.size = Kb) && decide (pEndLo ≤ pEndHi) &&
         decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) then false
    else
      let y0 := pEndLo
      let y1 := if pEndLo < pEndHi then pEndHi else pEndLo + 1
      (List.range Kb).all fun r =>
        let lovLb := base.Z.getD r 0 - spec.lov16
        let Ls : List AffLine :=
          if spec.enforceLov then [⟨0, 1, pEndLo⟩, ⟨1, 1, lovLb⟩, spec.lStep]
          else [⟨0, 1, pEndLo⟩, spec.lStep]
        let Us : List AffLine := [⟨0, 1, pEndHi⟩, spec.uStep]
        match base.Y.getD r none with
        | none =>
          (List.range (base.X.size - 1)).all fun i =>
            checkEmptyStrip 6 (base.X.getD i 0) 1 (base.X.getD (i + 1) 0) 1 Ls Us
        | some yr =>
          decide (yr.size = base.X.size) &&
          (List.range (base.X.size - 1)).all fun i =>
            let x0 := base.X.getD i 0
            let x1 := base.X.getD (i + 1) 0
            let ctx : StepCtx := ⟨sh16, spec.lamN, spec.lamD,
              x0, x1, yr.getD i 0, yr.getD (i + 1) 0, y0, y1, 0, 0, spec.usePsi⟩
            checkStripQ16 6 x0 1 x1 1 Ls Us ctx

theorem checkBaseLayer_sound {sh16 pEndLo pEndHi : Int} {spec : BellmanStepSpec} {base : BellmanLayer}
    (hchk : checkBaseLayer sh16 pEndLo pEndHi spec base = true)
    {x y : ℝ}
    (hxLo : (base.X.getD 0 0 : ℝ) / (D16 : ℝ) ≤ x)
    (hxHi : x ≤ (base.X.getD (base.X.size - 1) 0 : ℝ) / (D16 : ℝ))
    (hyLo : (pEndLo : ℝ) / (D16 : ℝ) ≤ y) (hyHi : y ≤ (pEndHi : ℝ) / (D16 : ℝ))
    (hl_xy : spec.lStep.evalR x ≤ y) (hu_xy : y ≤ spec.uStep.evalR x)
    {r : Nat} (hr : r < base.Z.size - 1)
    (hlov : spec.enforceLov = true → (base.Z.getD r 0 - spec.lov16 : ℝ) / (D16 : ℝ) ≤ y - x) :
    LayerHolds base r x
      ((if spec.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + x - y) else 0) +
       ((spec.lamN : ℝ) / (spec.lamD : ℝ)) * (y - x)) := by
  unfold checkBaseLayer at hchk
  by_cases hsort : (checkStrictSorted base.X && checkStrictSorted base.Z) = false
  · simp [hsort] at hchk
  · have hsort_t : (checkStrictSorted base.X && checkStrictSorted base.Z) = true := by
      cases h : (checkStrictSorted base.X && checkStrictSorted base.Z) <;> simp_all
    simp only [hsort_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true] at hsort_t
    by_cases hok : (decide (base.Y.size = base.Z.size - 1) && decide (pEndLo ≤ pEndHi) &&
         decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) = false
    · simp [hok] at hchk
    · have hok_t : (decide (base.Y.size = base.Z.size - 1) && decide (pEndLo ≤ pEndHi) &&
           decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) = true := by
        cases h : (decide (base.Y.size = base.Z.size - 1) && decide (pEndLo ≤ pEndHi) &&
           decide (0 < spec.lStep.aD) && decide (0 < spec.uStep.aD) && decide (0 < spec.lamD)) <;> simp_all
      simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_t
      have hr_chk := hchk r hr
      set lovLb := base.Z.getD r 0 - spec.lov16
      set Ls : List AffLine :=
        if spec.enforceLov then [⟨0, 1, pEndLo⟩, ⟨1, 1, lovLb⟩, spec.lStep]
        else [⟨0, 1, pEndLo⟩, spec.lStep]
      set Us : List AffLine := [⟨0, 1, pEndHi⟩, spec.uStep]
      have hLpos : ∀ L ∈ Ls, 0 < L.aD := by
        intro L hL; dsimp [Ls] at hL; split at hL
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; rcases hL with rfl | rfl | rfl <;> first | (dsimp; omega) | omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL; rcases hL with rfl | rfl <;> first | (dsimp; omega) | omega
      have hUpos : ∀ U ∈ Us, 0 < U.aD := by
        intro U hU; simp only [Us, List.mem_cons, List.not_mem_nil, or_false] at hU; rcases hU with rfl | rfl <;> first | (dsimp; omega) | omega
      have hLs : ∀ L ∈ Ls, L.evalR x ≤ y := by
        intro L hL; dsimp [Ls] at hL; cases he : spec.enforceLov
        · simp only [he, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl
          · unfold AffLine.evalR; simpa using hyLo
          · exact hl_xy
        · simp only [he, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hL
          rcases hL with rfl | rfl | rfl
          · unfold AffLine.evalR; simpa using hyLo
          · unfold AffLine.evalR; simp only [Int.cast_one, one_mul, div_one]; dsimp [lovLb]; push_cast; linarith [hlov he]
          · exact hl_xy
      have hUs : ∀ U ∈ Us, y ≤ U.evalR x := by
        intro U hU; simp only [Us, List.mem_cons, List.not_mem_nil, or_false] at hU
        rcases hU with rfl | rfl
        · unfold AffLine.evalR; simpa using hyHi
        · exact hu_xy
      cases hyr : base.Y.getD r none with
      | none =>
        exfalso
        rw [hyr] at hr_chk; simp only [List.all_eq_true, List.mem_range] at hr_chk
        obtain ⟨i, hi, hiLo, hiHi⟩ := find_bracket_of_strictSorted hsort_t.1 hxLo hxHi
        exact checkEmptyStrip_sound (by omega) (by omega) hLpos hUpos (hr_chk i hi)
          (by simpa using hiLo) (by simpa using hiHi) hLs hUs
      | some yr =>
        rw [hyr] at hr_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hr_chk
        refine ⟨yr, hyr, fun i hi hiLo hiHi => ?_⟩
        have hdx := strictSorted_lt hsort_t.1 hi
        have hdy : pEndLo < (if pEndLo < pEndHi then pEndHi else pEndLo + 1) := by split <;> omega
        have hst := checkStripQ16_sound (by omega) (by omega) hLpos hUpos hdx hdy hok_t.2
          (hr_chk.2 i hi) (by simpa using hiLo) (by simpa using hiHi) hLs hUs
        unfold StepHolds evalSegR at hst
        simp only [Int.cast_zero, sub_self, zero_mul, zero_div, add_zero] at hst
        simpa [evalSegR] using hst

/-! ## Section 4: Pure-Int Box Propagation, Generic HKZ-Tail, Backward Induction & Master `Dm-2HKZ` Theorem -/

set_option maxHeartbeats 800000

/-- Exact floor division `⌊a / b⌋` for `b > 0` via `Int.ediv`. -/
def floorDiv (a b : Int) : Int := a.ediv b

/-- Exact ceil division `⌈a / b⌉` for `b > 0` via `Int.ediv`. -/
def ceilDiv (a b : Int) : Int := (a + b - 1).ediv b

def q24ToQ16Floor (x : Int) : Int := floorDiv x 256
def q24ToQ16Ceil  (x : Int) : Int := ceilDiv x 256

theorem floorDiv_mul_le {a b : Int} (hb : 0 < b) : b * floorDiv a b ≤ a := by
  unfold floorDiv
  have h1 : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a.emod b := Int.emod_nonneg a (by omega)
  linarith

theorem le_ceilDiv_mul {a b : Int} (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h1 : b * (a + b - 1).ediv b + (a + b - 1).emod b = a + b - 1 := Int.mul_ediv_add_emod (a + b - 1) b
  have h2 : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
  linarith

theorem floorDiv_le_real {a b : Int} (hb : 0 < b) :
    (floorDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR, mul_comm]
  exact_mod_cast floorDiv_mul_le hb

theorem real_le_ceilDiv {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR, mul_comm]
  exact_mod_cast le_ceilDiv_mul hb

theorem q24ToQ16Floor_le (x : Int) :
    (q24ToQ16Floor x : ℝ) / (D16 : ℝ) ≤ (x : ℝ) / (D24 : ℝ) := by
  have hmul : (256 : Int) * q24ToQ16Floor x ≤ x := floorDiv_mul_le (by omega)
  have hR : (256 : ℝ) * (q24ToQ16Floor x : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmul
  unfold D16 D24; norm_num at hR ⊢; linarith

theorem le_q24ToQ16Ceil (x : Int) :
    (x : ℝ) / (D24 : ℝ) ≤ (q24ToQ16Ceil x : ℝ) / (D16 : ℝ) := by
  have hmul : x ≤ (256 : Int) * q24ToQ16Ceil x := le_ceilDiv_mul (by omega)
  have hR : (x : ℝ) ≤ (256 : ℝ) * (q24ToQ16Ceil x : ℝ) := by exact_mod_cast hmul
  unfold D16 D24; norm_num at hR ⊢; linarith

/-- Helper: `Array.setIfInBounds` lookup via `getD`. -/
private theorem getD_setIfInBounds {α : Type} (arr : Array α) (i j : Nat) (v d : α)
    (hi : i < arr.size) :
    (arr.setIfInBounds i v).getD j d = if j = i then v else arr.getD j d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji, Ne.symm hji]

/-- Fast `O(1)` lookup lemma for `Array.ofFn` via `getD` (avoids `whnf` on `getInternal`!). -/
private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (t : Nat) (d : α) (ht : t < n) :
    (Array.ofFn f).getD t d = f ⟨t, ht⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [ht])]
  simp [Array.getElem_ofFn]

/-! ### 4.1 Generic HKZ-Tail Inequality (`hkz_tail_ineq_gen`) -/

def hkzTailTermQ24 (lnGbHi : Nat → Nat) (r : Nat) : Int :=
  if r ≤ 1 then 0 else ceilDiv ((lnGbHi r : Int) + EPS_FP_Q24) ((r - 1 : Nat) : Int)

def hkzTailSumQ24 (lnGbHi : Nat → Nat) : Nat → Int
  | 0 => 0
  | 1 => 0
  | r + 2 => hkzTailSumQ24 lnGbHi (r + 1) + hkzTailTermQ24 lnGbHi (r + 2)

def hkzTailRhs16 (lnGbHi : Nat → Nat) (L : Nat) : Int :=
  q24ToQ16Ceil ((L : Int) * hkzTailSumQ24 lnGbHi L)

private theorem hkz_avg_ineq_gen (lnGbHi : Nat → Nat) (z : Nat → ℝ) :
    ∀ L a : Nat, 1 ≤ L →
      (∀ i, a ≤ i → i < a + L - 1 → ∀ k, 2 ≤ k → i + k ≤ a + L →
        ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
          ((k : Int) * ((lnGbHi k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
      (∑ j ∈ Finset.Ico a (a + L), z j) / (L : ℝ) - z (a + L - 1) ≤
        (hkzTailSumQ24 lnGbHi L : ℝ) / (D24 : ℝ) := by
  intro L
  induction L with
  | zero => intro _ h; omega
  | succ m ih =>
    intro a _ hce
    cases m with
    | zero =>
      have hico : Finset.Ico a (a + 1) = {a} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.sum_singleton]
      simp [hkzTailSumQ24]
    | succ r =>
      have hsplit : Finset.Ico a (a + (r + 2)) = insert a (Finset.Ico (a + 1) (a + (r + 2))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have ha_not : a ∉ Finset.Ico (a + 1) (a + (r + 2)) := by simp
      have hsum : ∑ j ∈ Finset.Ico a (a + (r + 2)), z j =
          z a + ∑ j ∈ Finset.Ico (a + 1) (a + (r + 2)), z j := by
        rw [hsplit, Finset.sum_insert ha_not]
      have hce0 := hce a (le_refl a) (by omega) (r + 2) (by omega) (by omega)
      have hce_tail : ∀ i, a + 1 ≤ i → i < (a + 1) + (r + 1) - 1 → ∀ k, 2 ≤ k → i + k ≤ (a + 1) + (r + 1) →
          ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
            ((k : Int) * ((lnGbHi k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) :=
        fun i hi1 hi2 k hk1 hk2 => hce i (by omega) (by omega) k hk1 (by omega)
      have hih := ih (a + 1) (by omega) hce_tail
      have hidx1 : (a + 1) + (r + 1) = a + (r + 2) := by omega
      rw [hidx1] at hih
      set S := ∑ j ∈ Finset.Ico (a + 1) (a + (r + 2)), z j
      have hr1_pos : (0 : ℝ) < ((r + 1 : Nat) : ℝ) := by positivity
      have hr2_pos : (0 : ℝ) < ((r + 2 : Nat) : ℝ) := by positivity
      have hD24_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
      -- From `hce0`: `(r + 1) * z a - S ≤ (r + 2) * g / D24`
      -- Hence `(z a + S) / (r + 2) - S / (r + 1) = ((r + 1) * z a - S) / ((r + 2) * (r + 1)) ≤ g / ((r + 1) * D24)`
      have hdiff_eq : (z a + S) / ((r + 2 : Nat) : ℝ) - S / ((r + 1 : Nat) : ℝ) =
          (((r + 1 : Nat) : ℝ) * z a - S) / (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) := by
        have hcast : ((r + 2 : Nat) : ℝ) = ((r + 1 : Nat) : ℝ) + 1 := by push_cast; ring
        field_simp [hr1_pos.ne', hr2_pos.ne']
        rw [hcast]; ring
      have hstep : (z a + S) / ((r + 2 : Nat) : ℝ) - S / ((r + 1 : Nat) : ℝ) ≤
          (hkzTailTermQ24 lnGbHi (r + 2) : ℝ) / (D24 : ℝ) := by
        rw [hdiff_eq]
        have h1 : (((r + 1 : Nat) : ℝ) * z a - S) / (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) ≤
            ((((r + 2 : Nat) : Int) * ((lnGbHi (r + 2) : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) /
            (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          simpa using hce0
        have h2 : ((((r + 2 : Nat) : Int) * ((lnGbHi (r + 2) : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) /
            (((r + 2 : Nat) : ℝ) * ((r + 1 : Nat) : ℝ)) =
            ((((lnGbHi (r + 2) : Int) + EPS_FP_Q24 : Int) : ℝ) / (((r + 1 : Nat) : Int) : ℝ)) / (D24 : ℝ) := by
          push_cast
          field_simp [hr1_pos.ne', hr2_pos.ne', hD24_pos.ne']
        have hceil : ((((lnGbHi (r + 2) : Int) + EPS_FP_Q24 : Int) : ℝ) / (((r + 1 : Nat) : Int) : ℝ)) ≤
            (hkzTailTermQ24 lnGbHi (r + 2) : ℝ) := by
          unfold hkzTailTermQ24
          simp only [show ¬ (r + 2 ≤ 1) by omega, ↓reduceIte]
          have hc := real_le_ceilDiv (a := (lnGbHi (r + 2) : Int) + EPS_FP_Q24) (b := ((r + 1 : Nat) : Int)) (by omega)
          simpa using hc
        have h3 : ((((lnGbHi (r + 2) : Int) + EPS_FP_Q24 : Int) : ℝ) / (((r + 1 : Nat) : Int) : ℝ)) / (D24 : ℝ) ≤
            (hkzTailTermQ24 lnGbHi (r + 2) : ℝ) / (D24 : ℝ) :=
          div_le_div_of_nonneg_right hceil hD24_pos.le
        exact h1.trans (h2 ▸ h3)
      rw [hsum]
      have hsum_eq : hkzTailSumQ24 lnGbHi (r + 1 + 1) =
          hkzTailSumQ24 lnGbHi (r + 1) + hkzTailTermQ24 lnGbHi (r + 1 + 1) := rfl
      rw [hsum_eq, Int.cast_add, add_div (hkzTailSumQ24 lnGbHi (r + 1) : ℝ)]
      change (z a + S) / ((r + 2 : Nat) : ℝ) - z (a + (r + 2) - 1) ≤
        (hkzTailSumQ24 lnGbHi (r + 1) : ℝ) / (D24 : ℝ) +
        (hkzTailTermQ24 lnGbHi (r + 2) : ℝ) / (D24 : ℝ)
      linarith [hstep, hih]

theorem hkz_tail_ineq_gen (lnGbHi : Nat → Nat) {z : Nat → ℝ} {a L : Nat} (hL : 1 ≤ L)
    (hce : ∀ i, a ≤ i → i < a + L - 1 → ∀ k, 2 ≤ k → i + k ≤ a + L →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbHi k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    (∑ j ∈ Finset.Ico a (a + L), z j) - (L : ℝ) * z (a + L - 1) ≤
      (hkzTailRhs16 lnGbHi L : ℝ) / (D16 : ℝ) := by
  have havg := hkz_avg_ineq_gen lnGbHi z L a hL hce
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hmul : (L : ℝ) * ((∑ j ∈ Finset.Ico a (a + L), z j) / (L : ℝ) - z (a + L - 1)) ≤
      (L : ℝ) * ((hkzTailSumQ24 lnGbHi L : ℝ) / (D24 : ℝ)) :=
    mul_le_mul_of_nonneg_left havg hLpos.le
  have hlhs : (L : ℝ) * ((∑ j ∈ Finset.Ico a (a + L), z j) / (L : ℝ) - z (a + L - 1)) =
      (∑ j ∈ Finset.Ico a (a + L), z j) - (L : ℝ) * z (a + L - 1) := by
    field_simp [hLpos.ne']
  have hrhs : (L : ℝ) * ((hkzTailSumQ24 lnGbHi L : ℝ) / (D24 : ℝ)) =
      (((L : Int) * hkzTailSumQ24 lnGbHi L : Int) : ℝ) / (D24 : ℝ) := by
    push_cast; ring
  rw [hlhs, hrhs] at hmul
  exact hmul.trans (le_q24ToQ16Ceil _)

/-! ### 4.2 Non-Circular 3-Pass Pure-Int Affine Box Propagation (`computeHalfBox`) -/

private def defaultStepSpec : BellmanStepSpec :=
  ⟨⟨0, 1, 0⟩, ⟨0, 1, 0⟩, false, 0, false, 0, 1⟩

structure HalfSpec where
  len      : Nat
  specs    : Array BellmanStepSpec
  prefLo   : Array Int
  pStartLo : Int
  pStartHi : Int
  pEndLo   : Int
  pEndHi   : Int

structure HalfBox where
  pLo   : Array Int
  pHi   : Array Int
  zLo   : Array Int
  zHi   : Array Int
  empty : Bool

def HalfSpecValid (hs : HalfSpec) (P : Nat → ℝ) : Prop :=
  1 ≤ hs.len ∧ hs.specs.size = hs.len ∧ hs.prefLo.size = hs.len + 1 ∧
  (hs.pStartLo : ℝ) / (D16 : ℝ) ≤ P 0 ∧ P 0 ≤ (hs.pStartHi : ℝ) / (D16 : ℝ) ∧
  (hs.pEndLo : ℝ) / (D16 : ℝ) ≤ P hs.len ∧ P hs.len ≤ (hs.pEndHi : ℝ) / (D16 : ℝ) ∧
  (∀ t ≤ hs.len, (hs.prefLo.getD t 0 : ℝ) / (D16 : ℝ) ≤ P t) ∧
  (∀ t < hs.len,
    let sp := hs.specs.getD t defaultStepSpec
    0 ≤ sp.lStep.aN ∧ 0 < sp.lStep.aD ∧ sp.lStep.evalR (P t) ≤ P (t + 1) ∧
    0 ≤ sp.uStep.aN ∧ 0 < sp.uStep.aD ∧ P (t + 1) ≤ sp.uStep.evalR (P t) ∧
    0 < sp.lamD ∧
    (t = 0 → sp.enforceLov = false) ∧
    (0 < t → sp.enforceLov = true →
      (P t - P (t - 1)) - (P (t + 1) - P t) ≤ (sp.lov16 : ℝ) / (D16 : ℝ)))

private def BoxEncloses (P : Nat → ℝ) (len : Nat) (pLo pHi : Array Int) : Prop :=
  pLo.size = len + 1 ∧ pHi.size = len + 1 ∧
  ∀ t ≤ len, (pLo.getD t 0 : ℝ) / (D16 : ℝ) ≤ P t ∧ P t ≤ (pHi.getD t 0 : ℝ) / (D16 : ℝ)

private def fwdStepLo (sp : BellmanStepSpec) (lo : Int) : Int :=
  floorDiv (sp.lStep.aN * lo + sp.lStep.bN) sp.lStep.aD

private def fwdStepHi (sp : BellmanStepSpec) (hi : Int) : Int :=
  ceilDiv (sp.uStep.aN * hi + sp.uStep.bN) sp.uStep.aD

private def bwdStepLo (sp : BellmanStepSpec) (loCur loNxt : Int) : Int :=
  if 0 < sp.uStep.aN then max loCur (floorDiv (sp.uStep.aD * loNxt - sp.uStep.bN) sp.uStep.aN) else loCur

private def bwdStepHi (sp : BellmanStepSpec) (hiCur hiNxt : Int) : Int :=
  let h1 := if 0 < sp.lStep.aN then min hiCur (ceilDiv (sp.lStep.aD * hiNxt - sp.lStep.bN) sp.lStep.aN) else hiCur
  let den := sp.lStep.aN * sp.uStep.aD - sp.uStep.aN * sp.lStep.aD
  if 0 < den then min h1 (ceilDiv (sp.uStep.bN * sp.lStep.aD - sp.lStep.bN * sp.uStep.aD) den) else h1

private theorem affLine_evalR_eq (L : AffLine) (x : ℝ) (haD : 0 < L.aD) :
    L.evalR x = ((L.aN : ℝ) / (L.aD : ℝ)) * x + (L.bN : ℝ) / ((L.aD : ℝ) * (D16 : ℝ)) := by
  have haDR : (0 : ℝ) < (L.aD : ℝ) := by exact_mod_cast haD
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  unfold AffLine.evalR
  field_simp [haDR.ne', hD16.ne']

private theorem fwdStepLo_sound {sp : BellmanStepSpec} {lo : Int} {x y : ℝ}
    (haN : 0 ≤ sp.lStep.aN) (haD : 0 < sp.lStep.aD) (hxy : sp.lStep.evalR x ≤ y)
    (hx : (lo : ℝ) / (D16 : ℝ) ≤ x) :
    (fwdStepLo sp lo : ℝ) / (D16 : ℝ) ≤ y := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have haDR : (0 : ℝ) < (sp.lStep.aD : ℝ) := by exact_mod_cast haD
  have haNR : (0 : ℝ) ≤ (sp.lStep.aN : ℝ) := by exact_mod_cast haN
  have h1 : (fwdStepLo sp lo : ℝ) ≤ ((sp.lStep.aN * lo + sp.lStep.bN : Int) : ℝ) / (sp.lStep.aD : ℝ) :=
    floorDiv_le_real haD
  have h2 : (fwdStepLo sp lo : ℝ) / (D16 : ℝ) ≤
      ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ)) * ((lo : ℝ) / (D16 : ℝ)) +
      (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ)) := by
    have := div_le_div_of_nonneg_right h1 hD16.le
    push_cast at this
    have heq : ((sp.lStep.aN : ℝ) * (lo : ℝ) + (sp.lStep.bN : ℝ)) / (sp.lStep.aD : ℝ) / (D16 : ℝ) =
        ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ)) * ((lo : ℝ) / (D16 : ℝ)) +
        (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ)) := by
      field_simp [haDR.ne', hD16.ne']
    linarith
  have h3 : ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ)) * ((lo : ℝ) / (D16 : ℝ)) ≤
      ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ)) * x :=
    mul_le_mul_of_nonneg_left hx (div_nonneg haNR haDR.le)
  rw [affLine_evalR_eq sp.lStep x haD] at hxy
  linarith

private theorem fwdStepHi_sound {sp : BellmanStepSpec} {hi : Int} {x y : ℝ}
    (haN : 0 ≤ sp.uStep.aN) (haD : 0 < sp.uStep.aD) (hxy : y ≤ sp.uStep.evalR x)
    (hx : x ≤ (hi : ℝ) / (D16 : ℝ)) :
    y ≤ (fwdStepHi sp hi : ℝ) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have haDR : (0 : ℝ) < (sp.uStep.aD : ℝ) := by exact_mod_cast haD
  have haNR : (0 : ℝ) ≤ (sp.uStep.aN : ℝ) := by exact_mod_cast haN
  have h1 : ((sp.uStep.aN * hi + sp.uStep.bN : Int) : ℝ) / (sp.uStep.aD : ℝ) ≤ (fwdStepHi sp hi : ℝ) :=
    real_le_ceilDiv haD
  have h2 : ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ)) * ((hi : ℝ) / (D16 : ℝ)) +
      (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ)) ≤ (fwdStepHi sp hi : ℝ) / (D16 : ℝ) := by
    have := div_le_div_of_nonneg_right h1 hD16.le
    push_cast at this
    have heq : ((sp.uStep.aN : ℝ) * (hi : ℝ) + (sp.uStep.bN : ℝ)) / (sp.uStep.aD : ℝ) / (D16 : ℝ) =
        ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ)) * ((hi : ℝ) / (D16 : ℝ)) +
        (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ)) := by
      field_simp [haDR.ne', hD16.ne']
    linarith
  have h3 : ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ)) * x ≤
      ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ)) * ((hi : ℝ) / (D16 : ℝ)) :=
    mul_le_mul_of_nonneg_left hx (div_nonneg haNR haDR.le)
  rw [affLine_evalR_eq sp.uStep x haD] at hxy
  linarith

private theorem bwdStepLo_sound {sp : BellmanStepSpec} {loCur loNxt : Int} {x y : ℝ}
    (haD : 0 < sp.uStep.aD) (hxy : y ≤ sp.uStep.evalR x)
    (hx : (loCur : ℝ) / (D16 : ℝ) ≤ x) (hy : (loNxt : ℝ) / (D16 : ℝ) ≤ y) :
    (bwdStepLo sp loCur loNxt : ℝ) / (D16 : ℝ) ≤ x := by
  unfold bwdStepLo
  split_ifs with haN
  · have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
    have haNR : (0 : ℝ) < (sp.uStep.aN : ℝ) := by exact_mod_cast haN
    have haDR : (0 : ℝ) < (sp.uStep.aD : ℝ) := by exact_mod_cast haD
    by_cases hm : loCur ≤ floorDiv (sp.uStep.aD * loNxt - sp.uStep.bN) sp.uStep.aN
    · rw [max_eq_right hm]
      have h1 := floorDiv_le_real (a := sp.uStep.aD * loNxt - sp.uStep.bN) haN
      have h2 := div_le_div_of_nonneg_right h1 hD16.le
      rw [affLine_evalR_eq sp.uStep x haD] at hxy
      have h3 : (sp.uStep.aD : ℝ) * ((loNxt : ℝ) / (D16 : ℝ)) ≤
          (sp.uStep.aN : ℝ) * x + (sp.uStep.bN : ℝ) / (D16 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (hy.trans hxy) haDR.le
        have hrhs : (sp.uStep.aD : ℝ) * ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ) * x +
            (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ))) =
            (sp.uStep.aN : ℝ) * x + (sp.uStep.bN : ℝ) / (D16 : ℝ) := by
          field_simp [haDR.ne', hD16.ne']
        linarith
      have h4 : ((sp.uStep.aD * loNxt - sp.uStep.bN : Int) : ℝ) / (sp.uStep.aN : ℝ) / (D16 : ℝ) ≤ x := by
        push_cast
        have heq : ((sp.uStep.aD : ℝ) * (loNxt : ℝ) - (sp.uStep.bN : ℝ)) / (sp.uStep.aN : ℝ) / (D16 : ℝ) =
            ((sp.uStep.aD : ℝ) * ((loNxt : ℝ) / (D16 : ℝ)) - (sp.uStep.bN : ℝ) / (D16 : ℝ)) / (sp.uStep.aN : ℝ) := by
          field_simp [haNR.ne', hD16.ne']
        rw [heq, div_le_iff₀ haNR]; linarith
      exact h2.trans h4
    · rw [max_eq_left (by omega)]; exact hx
  · exact hx

private theorem bwdStepHi_sound {sp : BellmanStepSpec} {hiCur hiNxt : Int} {x y : ℝ}
    (haDL : 0 < sp.lStep.aD) (haDU : 0 < sp.uStep.aD)
    (hxyL : sp.lStep.evalR x ≤ y) (hxyU : y ≤ sp.uStep.evalR x)
    (hx : x ≤ (hiCur : ℝ) / (D16 : ℝ)) (hy : y ≤ (hiNxt : ℝ) / (D16 : ℝ)) :
    x ≤ (bwdStepHi sp hiCur hiNxt : ℝ) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have h1_ok : x ≤ ((if 0 < sp.lStep.aN then min hiCur (ceilDiv (sp.lStep.aD * hiNxt - sp.lStep.bN) sp.lStep.aN) else hiCur : Int) : ℝ) / (D16 : ℝ) := by
    split_ifs with haN
    · have haNR : (0 : ℝ) < (sp.lStep.aN : ℝ) := by exact_mod_cast haN
      have haDR : (0 : ℝ) < (sp.lStep.aD : ℝ) := by exact_mod_cast haDL
      by_cases hm : hiCur ≤ ceilDiv (sp.lStep.aD * hiNxt - sp.lStep.bN) sp.lStep.aN
      · rw [min_eq_left hm]; exact hx
      · rw [min_eq_right (by omega)]
        have h1 := real_le_ceilDiv (a := sp.lStep.aD * hiNxt - sp.lStep.bN) haN
        have h2 := div_le_div_of_nonneg_right h1 hD16.le
        have hxy' := hxyL
        rw [affLine_evalR_eq sp.lStep x haDL] at hxy'
        have h3 : (sp.lStep.aN : ℝ) * x + (sp.lStep.bN : ℝ) / (D16 : ℝ) ≤
            (sp.lStep.aD : ℝ) * ((hiNxt : ℝ) / (D16 : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left (hxy'.trans hy) haDR.le
          have hlhs : (sp.lStep.aD : ℝ) * ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ) * x +
              (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ))) =
              (sp.lStep.aN : ℝ) * x + (sp.lStep.bN : ℝ) / (D16 : ℝ) := by
            field_simp [haDR.ne', hD16.ne']
          linarith
        have h4 : x ≤ ((sp.lStep.aD * hiNxt - sp.lStep.bN : Int) : ℝ) / (sp.lStep.aN : ℝ) / (D16 : ℝ) := by
          push_cast
          have heq : ((sp.lStep.aD : ℝ) * (hiNxt : ℝ) - (sp.lStep.bN : ℝ)) / (sp.lStep.aN : ℝ) / (D16 : ℝ) =
              ((sp.lStep.aD : ℝ) * ((hiNxt : ℝ) / (D16 : ℝ)) - (sp.lStep.bN : ℝ) / (D16 : ℝ)) / (sp.lStep.aN : ℝ) := by
            field_simp [haNR.ne', hD16.ne']
          rw [heq, le_div_iff₀ haNR]; linarith
        exact h4.trans h2
    · exact hx
  unfold bwdStepHi
  set h1 := if 0 < sp.lStep.aN then min hiCur (ceilDiv (sp.lStep.aD * hiNxt - sp.lStep.bN) sp.lStep.aN) else hiCur
  set den := sp.lStep.aN * sp.uStep.aD - sp.uStep.aN * sp.lStep.aD
  by_cases hden : 0 < den
  · simp only [hden, ↓reduceIte]
    by_cases hm : h1 ≤ ceilDiv (sp.uStep.bN * sp.lStep.aD - sp.lStep.bN * sp.uStep.aD) den
    · rw [min_eq_left hm]; exact h1_ok
    · rw [min_eq_right (by omega)]
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have haDLR : (0 : ℝ) < (sp.lStep.aD : ℝ) := by exact_mod_cast haDL
      have haDUR : (0 : ℝ) < (sp.uStep.aD : ℝ) := by exact_mod_cast haDU
      have hle := hxyL.trans hxyU
      rw [affLine_evalR_eq sp.lStep x haDL, affLine_evalR_eq sp.uStep x haDU] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (mul_pos haDLR haDUR).le
      have hlhs : ((sp.lStep.aD : ℝ) * (sp.uStep.aD : ℝ)) *
          ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ) * x + (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ))) =
          (sp.lStep.aN : ℝ) * (sp.uStep.aD : ℝ) * x + (sp.lStep.bN : ℝ) * (sp.uStep.aD : ℝ) / (D16 : ℝ) := by
        field_simp [haDLR.ne', haDUR.ne', hD16.ne']
      have hrhs : ((sp.lStep.aD : ℝ) * (sp.uStep.aD : ℝ)) *
          ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ) * x + (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ))) =
          (sp.uStep.aN : ℝ) * (sp.lStep.aD : ℝ) * x + (sp.uStep.bN : ℝ) * (sp.lStep.aD : ℝ) / (D16 : ℝ) := by
        field_simp [haDLR.ne', haDUR.ne', hD16.ne']
      have hdx : (den : ℝ) * x ≤ ((sp.uStep.bN * sp.lStep.aD - sp.lStep.bN * sp.uStep.aD : Int) : ℝ) / (D16 : ℝ) := by
        dsimp only [den]; push_cast; rw [sub_div]; linarith
      have hx_le : x ≤ ((sp.uStep.bN * sp.lStep.aD - sp.lStep.bN * sp.uStep.aD : Int) : ℝ) / (den : ℝ) / (D16 : ℝ) := by
        rw [div_right_comm, le_div_iff₀ hdenR]; linarith
      exact hx_le.trans (div_le_div_of_nonneg_right (real_le_ceilDiv hden) hD16.le)
  · simp only [hden, ↓reduceIte]; exact h1_ok

/-- Initial forward pass building `pLo[0..len], pHi[0..len]` from `pStart`, `prefLo`, `specs`, `pEnd`. -/
private def initBoxLoop (hs : HalfSpec) : Nat → Array Int → Array Int → Array Int × Array Int
  | 0, pLo, pHi => (pLo, pHi)
  | rem + 1, pLo, pHi =>
    let t := hs.len - (rem + 1)
    let sp := hs.specs.getD t defaultStepSpec
    let loPrev := pLo.getD t 0
    let hiPrev := pHi.getD t 0
    let loNxt := max (hs.prefLo.getD (t + 1) 0) (fwdStepLo sp loPrev)
    let hiNxt := fwdStepHi sp hiPrev
    initBoxLoop hs rem (pLo.push loNxt) (pHi.push hiNxt)

private def initBox (hs : HalfSpec) : Array Int × Array Int :=
  let lo0 := max hs.pStartLo (hs.prefLo.getD 0 0)
  let (pLo1, pHi1) := initBoxLoop hs hs.len #[lo0] #[hs.pStartHi]
  let loEnd := max (pLo1.getD hs.len 0) hs.pEndLo
  let hiEnd := min (pHi1.getD hs.len 0) hs.pEndHi
  (pLo1.setIfInBounds hs.len loEnd, pHi1.setIfInBounds hs.len hiEnd)

private def refineBwdLoop (hs : HalfSpec) : Nat → Array Int → Array Int → Array Int × Array Int
  | 0, pLo, pHi => (pLo, pHi)
  | t + 1, pLo, pHi =>
    let sp := hs.specs.getD t defaultStepSpec
    let loNew := bwdStepLo sp (pLo.getD t 0) (pLo.getD (t + 1) 0)
    let hiNew := bwdStepHi sp (pHi.getD t 0) (pHi.getD (t + 1) 0)
    refineBwdLoop hs t (pLo.setIfInBounds t loNew) (pHi.setIfInBounds t hiNew)

private def refineFwdLoop (hs : HalfSpec) : Nat → Array Int → Array Int → Array Int × Array Int
  | 0, pLo, pHi => (pLo, pHi)
  | rem + 1, pLo, pHi =>
    let t := hs.len - (rem + 1)
    let sp := hs.specs.getD t defaultStepSpec
    let loNew := max (pLo.getD (t + 1) 0) (fwdStepLo sp (pLo.getD t 0))
    let hiNew := min (pHi.getD (t + 1) 0) (fwdStepHi sp (pHi.getD t 0))
    refineFwdLoop hs rem (pLo.setIfInBounds (t + 1) loNew) (pHi.setIfInBounds (t + 1) hiNew)

private def refineRounds (hs : HalfSpec) : Nat → Array Int → Array Int → Array Int × Array Int
  | 0, pLo, pHi => (pLo, pHi)
  | k + 1, pLo, pHi =>
    let (lo1, hi1) := refineBwdLoop hs hs.len pLo pHi
    let (lo2, hi2) := refineFwdLoop hs hs.len lo1 hi1
    refineRounds hs k lo2 hi2

private def zLoOfStep (sp : BellmanStepSpec) (loX hiX loY : Int) : Int :=
  let base := loY - hiX
  if sp.lStep.aD ≤ sp.lStep.aN then
    max base (floorDiv ((sp.lStep.aN - sp.lStep.aD) * loX + sp.lStep.bN) sp.lStep.aD)
  else base

private def zHiOfStep (sp : BellmanStepSpec) (loX hiY : Int) : Int :=
  let base := hiY - loX
  if sp.uStep.aN ≤ sp.uStep.aD then
    min base (ceilDiv ((sp.uStep.aN - sp.uStep.aD) * loX + sp.uStep.bN) sp.uStep.aD)
  else base

def computeHalfBox (hs : HalfSpec) : HalfBox :=
  let (pLo0, pHi0) := initBox hs
  let (pLo, pHi) := refineRounds hs 3 pLo0 pHi0
  let zLo := Array.ofFn (n := hs.len) fun i =>
    zLoOfStep (hs.specs.getD i.1 defaultStepSpec) (pLo.getD i.1 0) (pHi.getD i.1 0) (pLo.getD (i.1 + 1) 0)
  let zHi := Array.ofFn (n := hs.len) fun i =>
    zHiOfStep (hs.specs.getD i.1 defaultStepSpec) (pLo.getD i.1 0) (pHi.getD (i.1 + 1) 0)
  let empty :=
    (List.range (hs.len + 1)).any (fun t => decide (pHi.getD t 0 < pLo.getD t 0)) ||
    (List.range hs.len).any (fun t => decide (zHi.getD t 0 < zLo.getD t 0))
  ⟨pLo, pHi, zLo, zHi, empty⟩

private theorem getD_push {α : Type} (arr : Array α) (v d : α) (j : Nat) :
    (arr.push v).getD j d = if j = arr.size then v else arr.getD j d := by
  simp only [Array.getD, Array.size_push]
  by_cases hj : j < arr.size
  · have hne : j ≠ arr.size := by omega
    have hlt : j < arr.size + 1 := by omega
    simp [hj, hne, hlt, Array.getElem_push_lt hj]
  · by_cases heq : j = arr.size
    · subst heq; simp [Array.getElem_push_eq]
    · have hge : ¬ j < arr.size + 1 := by omega
      simp [hj, heq, hge]

private theorem initBoxLoop_sound {hs : HalfSpec} {P : Nat → ℝ} (hV : HalfSpecValid hs P) :
    ∀ rem pLo pHi,
      rem ≤ hs.len →
      pLo.size = hs.len - rem + 1 → pHi.size = hs.len - rem + 1 →
      (∀ t ≤ hs.len - rem, (pLo.getD t 0 : ℝ) / (D16 : ℝ) ≤ P t ∧ P t ≤ (pHi.getD t 0 : ℝ) / (D16 : ℝ)) →
      BoxEncloses P hs.len (initBoxLoop hs rem pLo pHi).1 (initBoxLoop hs rem pLo pHi).2 := by
  intro rem
  induction rem with
  | zero =>
    intro pLo pHi _ hsz1 hsz2 hcur
    unfold initBoxLoop
    exact ⟨by omega, by omega, fun t ht => hcur t (by omega)⟩
  | succ r ih =>
    intro pLo pHi hrem hsz1 hsz2 hcur
    unfold initBoxLoop
    set t := hs.len - (r + 1)
    have ht_lt : t < hs.len := by omega
    have ht_eq : hs.len - r = t + 1 := by omega
    have hsp := hV.2.2.2.2.2.2.2.2 t ht_lt
    have ht_cur := hcur t (by omega)
    have hlo_ok : ((max (hs.prefLo.getD (t + 1) 0) (fwdStepLo (hs.specs.getD t defaultStepSpec) (pLo.getD t 0)) : Int) : ℝ) / (D16 : ℝ) ≤ P (t + 1) := by
      have h1 := hV.2.2.2.2.2.2.2.1 (t + 1) (by omega)
      have h2 := fwdStepLo_sound hsp.1 hsp.2.1 hsp.2.2.1 ht_cur.1
      by_cases hm : hs.prefLo.getD (t + 1) 0 ≤ fwdStepLo (hs.specs.getD t defaultStepSpec) (pLo.getD t 0)
      · rw [max_eq_right hm]; exact h2
      · rw [max_eq_left (by omega)]; exact h1
    have hhi_ok : P (t + 1) ≤ (fwdStepHi (hs.specs.getD t defaultStepSpec) (pHi.getD t 0) : ℝ) / (D16 : ℝ) :=
      fwdStepHi_sound hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 ht_cur.2
    apply ih _ _ (by omega) (by simp only [Array.size_push]; omega) (by simp only [Array.size_push]; omega)
    intro j hj
    rw [getD_push, getD_push]
    by_cases hje : j = t + 1
    · subst hje
      have hsz1' : pLo.size = t + 1 := by omega
      have hsz2' : pHi.size = t + 1 := by omega
      simp only [hsz1', hsz2', ↓reduceIte]
      exact ⟨hlo_ok, hhi_ok⟩
    · simp only [show j ≠ pLo.size by omega, show j ≠ pHi.size by omega, ↓reduceIte]
      exact hcur j (by omega)

private theorem initBox_sound {hs : HalfSpec} {P : Nat → ℝ} (hV : HalfSpecValid hs P) :
    BoxEncloses P hs.len (initBox hs).1 (initBox hs).2 := by
  unfold initBox
  have h0 : ((max hs.pStartLo (hs.prefLo.getD 0 0) : Int) : ℝ) / (D16 : ℝ) ≤ P 0 := by
    by_cases hm : hs.pStartLo ≤ hs.prefLo.getD 0 0
    · rw [max_eq_right hm]; exact hV.2.2.2.2.2.2.2.1 0 (Nat.zero_le _)
    · rw [max_eq_left (by omega)]; exact hV.2.2.2.1
  have hloop := initBoxLoop_sound hV hs.len #[max hs.pStartLo (hs.prefLo.getD 0 0)] #[hs.pStartHi]
    (le_refl _) (by simp) (by simp) (by
      intro t ht
      have ht0 : t = 0 := by omega
      subst ht0; exact ⟨h0, hV.2.2.2.2.1⟩)
  rcases hloop with ⟨hsz1, hsz2, hbd⟩
  refine ⟨by simp only [Array.size_setIfInBounds, hsz1], by simp only [Array.size_setIfInBounds, hsz2], fun t ht => ?_⟩
  rw [getD_setIfInBounds _ _ _ _ _ (by omega), getD_setIfInBounds _ _ _ _ _ (by omega)]
  by_cases hte : t = hs.len
  · subst hte; simp only [↓reduceIte]
    constructor
    · by_cases hm : (initBoxLoop hs hs.len #[max hs.pStartLo (hs.prefLo.getD 0 0)] #[hs.pStartHi]).1.getD hs.len 0 ≤ hs.pEndLo
      · rw [max_eq_right hm]; exact hV.2.2.2.2.2.1
      · rw [max_eq_left (by omega)]; exact (hbd hs.len (le_refl _)).1
    · by_cases hm : (initBoxLoop hs hs.len #[max hs.pStartLo (hs.prefLo.getD 0 0)] #[hs.pStartHi]).2.getD hs.len 0 ≤ hs.pEndHi
      · rw [min_eq_left hm]; exact (hbd hs.len (le_refl _)).2
      · rw [min_eq_right (by omega)]; exact hV.2.2.2.2.2.2.1
  · simp only [hte, ↓reduceIte]; exact hbd t ht

private theorem refineBwdLoop_sound {hs : HalfSpec} {P : Nat → ℝ} (hV : HalfSpecValid hs P) :
    ∀ k pLo pHi, k ≤ hs.len → BoxEncloses P hs.len pLo pHi →
      BoxEncloses P hs.len (refineBwdLoop hs k pLo pHi).1 (refineBwdLoop hs k pLo pHi).2 := by
  intro k
  induction k with
  | zero => intro pLo pHi _ hB; exact hB
  | succ t ih =>
    intro pLo pHi htk hB
    unfold refineBwdLoop
    rcases hB with ⟨hsz1, hsz2, hbd⟩
    have hsp := hV.2.2.2.2.2.2.2.2 t (by omega)
    have hlo_ok := bwdStepLo_sound hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 (hbd t (by omega)).1 (hbd (t + 1) (by omega)).1
    have hhi_ok := bwdStepHi_sound hsp.2.1 hsp.2.2.2.2.1 hsp.2.2.1 hsp.2.2.2.2.2.1 (hbd t (by omega)).2 (hbd (t + 1) (by omega)).2
    apply ih _ _ (by omega)
    refine ⟨by simp [Array.size_setIfInBounds, hsz1], by simp [Array.size_setIfInBounds, hsz2], fun j hj => ?_⟩
    rw [getD_setIfInBounds _ _ _ _ _ (by omega), getD_setIfInBounds _ _ _ _ _ (by omega)]
    by_cases hjt : j = t
    · subst hjt; simp only [↓reduceIte]; exact ⟨hlo_ok, hhi_ok⟩
    · simp only [hjt, ↓reduceIte]; exact hbd j hj

private theorem refineFwdLoop_sound {hs : HalfSpec} {P : Nat → ℝ} (hV : HalfSpecValid hs P) :
    ∀ rem pLo pHi, rem ≤ hs.len → BoxEncloses P hs.len pLo pHi →
      BoxEncloses P hs.len (refineFwdLoop hs rem pLo pHi).1 (refineFwdLoop hs rem pLo pHi).2 := by
  intro rem
  induction rem with
  | zero => intro pLo pHi _ hB; exact hB
  | succ r ih =>
    intro pLo pHi hr hB
    unfold refineFwdLoop
    rcases hB with ⟨hsz1, hsz2, hbd⟩
    set t := hs.len - (r + 1)
    have hsp := hV.2.2.2.2.2.2.2.2 t (by omega)
    have hlo_f := fwdStepLo_sound hsp.1 hsp.2.1 hsp.2.2.1 (hbd t (by omega)).1
    have hhi_f := fwdStepHi_sound hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 (hbd t (by omega)).2
    have hlo_ok : ((max (pLo.getD (t + 1) 0) (fwdStepLo (hs.specs.getD t defaultStepSpec) (pLo.getD t 0)) : Int) : ℝ) / (D16 : ℝ) ≤ P (t + 1) := by
      by_cases hm : pLo.getD (t + 1) 0 ≤ fwdStepLo (hs.specs.getD t defaultStepSpec) (pLo.getD t 0)
      · rw [max_eq_right hm]; exact hlo_f
      · rw [max_eq_left (by omega)]; exact (hbd (t + 1) (by omega)).1
    have hhi_ok : P (t + 1) ≤ ((min (pHi.getD (t + 1) 0) (fwdStepHi (hs.specs.getD t defaultStepSpec) (pHi.getD t 0)) : Int) : ℝ) / (D16 : ℝ) := by
      by_cases hm : pHi.getD (t + 1) 0 ≤ fwdStepHi (hs.specs.getD t defaultStepSpec) (pHi.getD t 0)
      · rw [min_eq_left hm]; exact (hbd (t + 1) (by omega)).2
      · rw [min_eq_right (by omega)]; exact hhi_f
    apply ih _ _ (by omega)
    refine ⟨by simp only [Array.size_setIfInBounds, hsz1], by simp only [Array.size_setIfInBounds, hsz2], fun j hj => ?_⟩
    rw [getD_setIfInBounds _ _ _ _ _ (by omega), getD_setIfInBounds _ _ _ _ _ (by omega)]
    by_cases hjt : j = t + 1
    · subst hjt; simp only [↓reduceIte]; exact ⟨hlo_ok, hhi_ok⟩
    · simp only [hjt, ↓reduceIte]; exact hbd j hj

private theorem refineRounds_sound {hs : HalfSpec} {P : Nat → ℝ} (hV : HalfSpecValid hs P) :
    ∀ k pLo pHi, BoxEncloses P hs.len pLo pHi →
      BoxEncloses P hs.len (refineRounds hs k pLo pHi).1 (refineRounds hs k pLo pHi).2 := by
  intro k
  induction k with
  | zero => intro pLo pHi hB; exact hB
  | succ m ih =>
    intro pLo pHi hB
    unfold refineRounds
    exact ih _ _ (refineFwdLoop_sound hV hs.len _ _ (le_refl _) (refineBwdLoop_sound hV hs.len pLo pHi (le_refl _) hB))

private theorem zLoOfStep_sound {sp : BellmanStepSpec} {loX hiX loY : Int} {x y : ℝ}
    (haD : 0 < sp.lStep.aD) (hxy : sp.lStep.evalR x ≤ y)
    (hx0 : (loX : ℝ) / (D16 : ℝ) ≤ x) (hx1 : x ≤ (hiX : ℝ) / (D16 : ℝ))
    (hy0 : (loY : ℝ) / (D16 : ℝ) ≤ y) :
    (zLoOfStep sp loX hiX loY : ℝ) / (D16 : ℝ) ≤ y - x := by
  have hbase : ((loY - hiX : Int) : ℝ) / (D16 : ℝ) ≤ y - x := by
    push_cast; rw [sub_div]; linarith
  unfold zLoOfStep
  split_ifs with hle
  · have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
    have haDR : (0 : ℝ) < (sp.lStep.aD : ℝ) := by exact_mod_cast haD
    have hdiff_nn : (0 : ℝ) ≤ ((sp.lStep.aN - sp.lStep.aD : Int) : ℝ) / (sp.lStep.aD : ℝ) := by
      have : (0 : ℝ) ≤ ((sp.lStep.aN - sp.lStep.aD : Int) : ℝ) := by exact_mod_cast (by omega : 0 ≤ sp.lStep.aN - sp.lStep.aD)
      exact div_nonneg this haDR.le
    by_cases hm : loY - hiX ≤ floorDiv ((sp.lStep.aN - sp.lStep.aD) * loX + sp.lStep.bN) sp.lStep.aD
    · rw [max_eq_right hm]
      have h1 := div_le_div_of_nonneg_right (floorDiv_le_real (a := (sp.lStep.aN - sp.lStep.aD) * loX + sp.lStep.bN) haD) hD16.le
      have heq : (((sp.lStep.aN - sp.lStep.aD) * loX + sp.lStep.bN : Int) : ℝ) / (sp.lStep.aD : ℝ) / (D16 : ℝ) =
          (((sp.lStep.aN - sp.lStep.aD : Int) : ℝ) / (sp.lStep.aD : ℝ)) * ((loX : ℝ) / (D16 : ℝ)) +
          (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ)) := by
        push_cast; field_simp [haDR.ne', hD16.ne']
      have hmul := mul_le_mul_of_nonneg_left hx0 hdiff_nn
      rw [affLine_evalR_eq sp.lStep x haD] at hxy
      have hsub : (((sp.lStep.aN - sp.lStep.aD : Int) : ℝ) / (sp.lStep.aD : ℝ)) * x +
          (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ)) =
          ((sp.lStep.aN : ℝ) / (sp.lStep.aD : ℝ)) * x + (sp.lStep.bN : ℝ) / ((sp.lStep.aD : ℝ) * (D16 : ℝ)) - x := by
        push_cast; field_simp [haDR.ne', hD16.ne']; ring
      linarith
    · rw [max_eq_left (by omega)]; exact hbase
  · exact hbase

private theorem zHiOfStep_sound {sp : BellmanStepSpec} {loX hiY : Int} {x y : ℝ}
    (haD : 0 < sp.uStep.aD) (hxy : y ≤ sp.uStep.evalR x)
    (hx0 : (loX : ℝ) / (D16 : ℝ) ≤ x) (hy1 : y ≤ (hiY : ℝ) / (D16 : ℝ)) :
    y - x ≤ (zHiOfStep sp loX hiY : ℝ) / (D16 : ℝ) := by
  have hbase : y - x ≤ ((hiY - loX : Int) : ℝ) / (D16 : ℝ) := by
    push_cast; rw [sub_div]; linarith
  unfold zHiOfStep
  split_ifs with hle
  · have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
    have haDR : (0 : ℝ) < (sp.uStep.aD : ℝ) := by exact_mod_cast haD
    have hdiff_np : ((sp.uStep.aN - sp.uStep.aD : Int) : ℝ) / (sp.uStep.aD : ℝ) ≤ 0 := by
      have : ((sp.uStep.aN - sp.uStep.aD : Int) : ℝ) ≤ 0 := by exact_mod_cast (by omega : sp.uStep.aN - sp.uStep.aD ≤ 0)
      exact div_nonpos_of_nonpos_of_nonneg this haDR.le
    by_cases hm : hiY - loX ≤ ceilDiv ((sp.uStep.aN - sp.uStep.aD) * loX + sp.uStep.bN) sp.uStep.aD
    · rw [min_eq_left hm]; exact hbase
    · rw [min_eq_right (by omega)]
      have h1 := div_le_div_of_nonneg_right (real_le_ceilDiv (a := (sp.uStep.aN - sp.uStep.aD) * loX + sp.uStep.bN) haD) hD16.le
      have heq : (((sp.uStep.aN - sp.uStep.aD) * loX + sp.uStep.bN : Int) : ℝ) / (sp.uStep.aD : ℝ) / (D16 : ℝ) =
          (((sp.uStep.aN - sp.uStep.aD : Int) : ℝ) / (sp.uStep.aD : ℝ)) * ((loX : ℝ) / (D16 : ℝ)) +
          (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ)) := by
        push_cast; field_simp [haDR.ne', hD16.ne']
      have hmul : (((sp.uStep.aN - sp.uStep.aD : Int) : ℝ) / (sp.uStep.aD : ℝ)) * x ≤
          (((sp.uStep.aN - sp.uStep.aD : Int) : ℝ) / (sp.uStep.aD : ℝ)) * ((loX : ℝ) / (D16 : ℝ)) :=
        mul_le_mul_of_nonpos_left hx0 hdiff_np
      rw [affLine_evalR_eq sp.uStep x haD] at hxy
      have hsub : (((sp.uStep.aN - sp.uStep.aD : Int) : ℝ) / (sp.uStep.aD : ℝ)) * x +
          (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ)) =
          ((sp.uStep.aN : ℝ) / (sp.uStep.aD : ℝ)) * x + (sp.uStep.bN : ℝ) / ((sp.uStep.aD : ℝ) * (D16 : ℝ)) - x := by
        push_cast; field_simp [haDR.ne', hD16.ne']; ring
      linarith
  · exact hbase

theorem computeHalfBox_sound {hs : HalfSpec} {P : Nat → ℝ} (hV : HalfSpecValid hs P) :
    let box := computeHalfBox hs
    box.empty = false ∧
    (∀ t ≤ hs.len, (box.pLo.getD t 0 : ℝ) / (D16 : ℝ) ≤ P t ∧ P t ≤ (box.pHi.getD t 0 : ℝ) / (D16 : ℝ)) ∧
    (∀ t < hs.len, (box.zLo.getD t 0 : ℝ) / (D16 : ℝ) ≤ P (t + 1) - P t ∧
      P (t + 1) - P t ≤ (box.zHi.getD t 0 : ℝ) / (D16 : ℝ)) := by
  have hB := refineRounds_sound hV 3 _ _ (initBox_sound hV)
  dsimp only [computeHalfBox]
  generalize hp : refineRounds hs 3 (initBox hs).1 (initBox hs).2 = pPair at hB ⊢
  rcases pPair with ⟨pLo, pHi⟩
  dsimp only at hB ⊢
  set zLoArr := Array.ofFn (n := hs.len) fun i =>
    zLoOfStep (hs.specs.getD i.1 defaultStepSpec) (pLo.getD i.1 0) (pHi.getD i.1 0) (pLo.getD (i.1 + 1) 0)
  set zHiArr := Array.ofFn (n := hs.len) fun i =>
    zHiOfStep (hs.specs.getD i.1 defaultStepSpec) (pLo.getD i.1 0) (pHi.getD (i.1 + 1) 0)
  have hz : ∀ t < hs.len,
      (zLoArr.getD t 0 : ℝ) / (D16 : ℝ) ≤ P (t + 1) - P t ∧
      P (t + 1) - P t ≤ (zHiArr.getD t 0 : ℝ) / (D16 : ℝ) := by
    intro t ht
    have hsp := hV.2.2.2.2.2.2.2.2 t ht
    have hbt := hB.2.2 t (by omega)
    have hbt1 := hB.2.2 (t + 1) (by omega)
    dsimp only [zLoArr, zHiArr]
    rw [getD_ofFn _ t 0 ht, getD_ofFn _ t 0 ht]
    exact ⟨zLoOfStep_sound hsp.2.1 hsp.2.2.1 hbt.1 hbt.2 hbt1.1,
           zHiOfStep_sound hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hbt.1 hbt1.2⟩
  have hne : ((List.range (hs.len + 1)).any (fun t => decide (pHi.getD t 0 < pLo.getD t 0)) ||
      (List.range hs.len).any (fun t => decide (zHiArr.getD t 0 < zLoArr.getD t 0))) = false := by
    have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
    cases h : ((List.range (hs.len + 1)).any (fun t => decide (pHi.getD t 0 < pLo.getD t 0)) ||
      (List.range hs.len).any (fun t => decide (zHiArr.getD t 0 < zLoArr.getD t 0)))
    · rfl
    · exfalso
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
      rcases h with ⟨t, ht, hlt⟩ | ⟨t, ht, hlt⟩
      · have hbt := hB.2.2 t (by omega)
        have hltR : (pHi.getD t 0 : ℝ) / (D16 : ℝ) < (pLo.getD t 0 : ℝ) / (D16 : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) hD16
        linarith
      · have hzt := hz t ht
        have hltR : (zHiArr.getD t 0 : ℝ) / (D16 : ℝ) < (zLoArr.getD t 0 : ℝ) / (D16 : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) hD16
        linarith
  exact ⟨hne, hB.2.2, hz⟩

/-! ### 4.3 Backward-Induction Half-Certificate Verifier (`checkHalfCertQ16`) -/

private def defaultLayer : BellmanLayer := ⟨#[0, 1], #[0, 1], #[none]⟩

def checkHalfCertQ16 (sh16 : Int) (hs : HalfSpec) (val16 : Int)
    (layersOpt : Option (Array BellmanLayer)) : Bool :=
  let box := computeHalfBox hs
  if box.empty then layersOpt.isNone
  else
    match layersOpt with
    | none => false
    | some layers =>
      if !(decide (1 ≤ hs.len) && decide (hs.specs.size = hs.len) && decide (layers.size = hs.len)) then false
      else
        -- Check domain coverage of every layer `t < hs.len`
        let covOk := (List.range hs.len).all fun t =>
          let lay := layers.getD t defaultLayer
          checkStrictSorted lay.X && checkStrictSorted lay.Z &&
          decide (lay.X.getD 0 0 ≤ box.pLo.getD t 0) &&
          decide (box.pHi.getD t 0 ≤ lay.X.getD (lay.X.size - 1) 0) &&
          (if t = 0 then true
           else decide (lay.Z.getD 0 0 ≤ box.zLo.getD (t - 1) 0) &&
                decide (box.zHi.getD (t - 1) 0 ≤ lay.Z.getD (lay.Z.size - 1) 0))
        if !covOk then false
        else
          -- Check top layer `t = 0`: K = 1 (`Z.size = 2`), single Y row bounded by `val16`
          let lay0 := layers.getD 0 defaultLayer
          let topOk :=
            decide (lay0.Z.size = 2) && decide (lay0.Y.size = 1) &&
            match lay0.Y.getD 0 none with
            | none => false
            | some y0 =>
              decide (y0.size = lay0.X.size) &&
              (List.range y0.size).all fun i => decide (y0.getD i 0 ≤ val16)
          if !topOk then false
          else
            -- Check base layer `t = hs.len - 1`
            let baseOk := checkBaseLayer sh16 hs.pEndLo hs.pEndHi
              (hs.specs.getD (hs.len - 1) defaultStepSpec)
              (layers.getD (hs.len - 1) defaultLayer)
            if !baseOk then false
            else
              -- Check all transitions `t = 0 .. hs.len - 2`
              (List.range (hs.len - 1)).all fun t =>
                checkTransition sh16 (hs.specs.getD t defaultStepSpec)
                  (layers.getD t defaultLayer) (layers.getD (t + 1) defaultLayer)

private noncomputable def stepTermR (sh16 : Int) (hs : HalfSpec) (P : Nat → ℝ) (t : Nat) : ℝ :=
  let sp := hs.specs.getD t defaultStepSpec
  (if sp.usePsi then psiHatR ((sh16 : ℝ) / (D16 : ℝ) + P t - P (t + 1)) else 0) +
  ((sp.lamN : ℝ) / (sp.lamD : ℝ)) * (P (t + 1) - P t)

theorem evalSegR_le_const {x0 x1 y0 y1 c : Int} {x : ℝ}
    (hx : x0 < x1) (hlo : (x0 : ℝ) / (D16 : ℝ) ≤ x) (hhi : x ≤ (x1 : ℝ) / (D16 : ℝ))
    (h0 : y0 ≤ c) (h1 : y1 ≤ c) :
    evalSegR x0 x1 y0 y1 x ≤ (c : ℝ) / (D16 : ℝ) := by
  have hmono := evalSegR_mono_y hx hlo hhi h0 h1
  unfold evalSegR at hmono
  simp only [sub_self, Int.cast_zero, zero_mul, zero_div, add_zero] at hmono
  exact hmono

theorem checkHalfCertQ16_sound {sh16 : Int} {hs : HalfSpec} {val16 : Int}
    {layersOpt : Option (Array BellmanLayer)} {P : Nat → ℝ}
    (hV : HalfSpecValid hs P)
    (hchk : checkHalfCertQ16 sh16 hs val16 layersOpt = true) :
    ∑ t ∈ Finset.range hs.len, stepTermR sh16 hs P t ≤ (val16 : ℝ) / (D16 : ℝ) := by
  have ⟨hNotEmpty, hpBox, hzBox⟩ := computeHalfBox_sound hV
  unfold checkHalfCertQ16 at hchk
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte] at hchk
  cases layersOpt with
  | none => cases hchk
  | some layers =>
    dsimp only at hchk
    by_cases hsz : (decide (1 ≤ hs.len) && decide (hs.specs.size = hs.len) && decide (layers.size = hs.len)) = false
    · simp only [hsz, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
    · have hsz_t : (decide (1 ≤ hs.len) && decide (hs.specs.size = hs.len) && decide (layers.size = hs.len)) = true := by
        cases h : (decide (1 ≤ hs.len) && decide (hs.specs.size = hs.len) && decide (layers.size = hs.len)) <;> simp_all
      simp only [hsz_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsz_t
      set box := computeHalfBox hs
      set covOk := (List.range hs.len).all fun t =>
        let lay := layers.getD t defaultLayer
        checkStrictSorted lay.X && checkStrictSorted lay.Z &&
        decide (lay.X.getD 0 0 ≤ box.pLo.getD t 0) &&
        decide (box.pHi.getD t 0 ≤ lay.X.getD (lay.X.size - 1) 0) &&
        (if t = 0 then true
         else decide (lay.Z.getD 0 0 ≤ box.zLo.getD (t - 1) 0) &&
              decide (box.zHi.getD (t - 1) 0 ≤ lay.Z.getD (lay.Z.size - 1) 0))
      by_cases hcov : covOk = false
      · simp only [hcov, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
      · have hcov_t : covOk = true := by cases h : covOk <;> simp_all
        simp only [hcov_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        set lay0 := layers.getD 0 defaultLayer
        set topOk := decide (lay0.Z.size = 2) && decide (lay0.Y.size = 1) &&
          match lay0.Y.getD 0 none with
          | none => false
          | some y0 =>
            decide (y0.size = lay0.X.size) &&
            (List.range y0.size).all fun i => decide (y0.getD i 0 ≤ val16)
        by_cases htop : topOk = false
        · simp only [htop, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
        · have htop_t : topOk = true := by cases h : topOk <;> simp_all
          simp only [htop_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          set baseOk := checkBaseLayer sh16 hs.pEndLo hs.pEndHi
            (hs.specs.getD (hs.len - 1) defaultStepSpec)
            (layers.getD (hs.len - 1) defaultLayer)
          by_cases hbase : baseOk = false
          · simp only [hbase, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
          · have hbase_t : baseOk = true := by cases h : baseOk <;> simp_all
            simp only [hbase_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              List.all_eq_true, List.mem_range] at hchk
            have hcov_all := List.all_eq_true.mp hcov_t
            have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
            -- Helper: extract X coverage for any `t < hs.len`
            have hXcov : ∀ t < hs.len,
                checkStrictSorted (layers.getD t defaultLayer).X = true ∧
                checkStrictSorted (layers.getD t defaultLayer).Z = true ∧
                ((layers.getD t defaultLayer).X.getD 0 0 : ℝ) / (D16 : ℝ) ≤ P t ∧
                P t ≤ ((layers.getD t defaultLayer).X.getD ((layers.getD t defaultLayer).X.size - 1) 0 : ℝ) / (D16 : ℝ) := by
              intro t ht
              have hc := hcov_all t (List.mem_range.mpr ht)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hbt := hpBox t (by omega)
              refine ⟨hc.1.1.1.1, hc.1.1.1.2, ?_, ?_⟩
              · exact (div_le_div_of_nonneg_right (by exact_mod_cast hc.1.1.2) hD16.le).trans hbt.1
              · exact hbt.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc.1.2) hD16.le)
            -- Helper: find `z`-bin `r` for any `1 ≤ t < hs.len`
            have hZbin : ∀ t, 1 ≤ t → t < hs.len →
                ∃ r < (layers.getD t defaultLayer).Z.size - 1,
                  ((layers.getD t defaultLayer).Z.getD r 0 : ℝ) / (D16 : ℝ) ≤ P t - P (t - 1) ∧
                  P t - P (t - 1) ≤ ((layers.getD t defaultLayer).Z.getD (r + 1) 0 : ℝ) / (D16 : ℝ) := by
              intro t ht1 ht2
              have hc := hcov_all t (List.mem_range.mpr ht2)
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hne0 : t ≠ 0 := by omega
              have hz_chk := hc.2
              simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hz_chk
              have hzt := hzBox (t - 1) (by omega)
              have hidx : t - 1 + 1 = t := by omega
              rw [hidx] at hzt
              have hzLo : ((layers.getD t defaultLayer).Z.getD 0 0 : ℝ) / (D16 : ℝ) ≤ P t - P (t - 1) :=
                (div_le_div_of_nonneg_right (by exact_mod_cast hz_chk.1) hD16.le).trans hzt.1
              have hzHi : P t - P (t - 1) ≤ ((layers.getD t defaultLayer).Z.getD ((layers.getD t defaultLayer).Z.size - 1) 0 : ℝ) / (D16 : ℝ) :=
                hzt.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hz_chk.2) hD16.le)
              exact find_bracket_of_strictSorted hc.1.1.1.2 hzLo hzHi
            -- Backward induction on `d = hs.len - 1 - t` (`d = 0 .. hs.len - 1`)!
            have hbwd : ∀ d, d < hs.len →
                ∀ r < (layers.getD (hs.len - 1 - d) defaultLayer).Z.size - 1,
                  (0 < hs.len - 1 - d →
                    ((layers.getD (hs.len - 1 - d) defaultLayer).Z.getD r 0 : ℝ) / (D16 : ℝ) ≤
                      P (hs.len - 1 - d) - P (hs.len - 1 - d - 1) ∧
                    P (hs.len - 1 - d) - P (hs.len - 1 - d - 1) ≤
                      ((layers.getD (hs.len - 1 - d) defaultLayer).Z.getD (r + 1) 0 : ℝ) / (D16 : ℝ)) →
                  LayerHolds (layers.getD (hs.len - 1 - d) defaultLayer) r (P (hs.len - 1 - d))
                    (∑ u ∈ Finset.Ico (hs.len - 1 - d) hs.len, stepTermR sh16 hs P u) := by
              intro d
              induction d with
              | zero =>
                intro hd r hr hz_r
                simp only [Nat.sub_zero] at hr hz_r ⊢
                set t := hs.len - 1
                have hico : Finset.Ico t hs.len = {t} := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
                rw [hico, Finset.sum_singleton]
                have hXc := hXcov t (by omega)
                have hsp := hV.2.2.2.2.2.2.2.2 t (by omega)
                have ht1 : t + 1 = hs.len := by omega
                have hbase_s := checkBaseLayer_sound hbase_t hXc.2.2.1 hXc.2.2.2
                  (by rw [ht1]; exact hV.2.2.2.2.2.1) (by rw [ht1]; exact hV.2.2.2.2.2.2.1)
                  hsp.2.2.1 hsp.2.2.2.2.2.1 hr (by
                    intro he
                    by_cases ht0 : 0 < t
                    · have hzr := hz_r ht0
                      have hlov := hsp.2.2.2.2.2.2.2.2 ht0 he
                      rw [sub_div]; linarith
                    · have h0 : t = 0 := by omega
                      have hf := hsp.2.2.2.2.2.2.2.1 h0
                      rw [hf] at he; cases he)
                exact hbase_s
              | succ d' ih =>
                intro hd r hr hz_r
                set t := hs.len - 1 - (d' + 1)
                have ht1_eq : hs.len - 1 - d' = t + 1 := by omega
                have ht_lt : t < hs.len - 1 := by omega
                have hsplit : Finset.Ico t hs.len = insert t (Finset.Ico (t + 1) hs.len) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                have ht_not : t ∉ Finset.Ico (t + 1) hs.len := by simp
                rw [hsplit, Finset.sum_insert ht_not]
                obtain ⟨rp, hrp, hzp0, hzp1⟩ := hZbin (t + 1) (by omega) (by omega)
                have hzp0' : ((layers.getD (t + 1) defaultLayer).Z.getD rp 0 : ℝ) / (D16 : ℝ) ≤ P (t + 1) - P t := by
                  simpa using hzp0
                have hzp1' : P (t + 1) - P t ≤ ((layers.getD (t + 1) defaultLayer).Z.getD (rp + 1) 0 : ℝ) / (D16 : ℝ) := by
                  simpa using hzp1
                have hnxt : LayerHolds (layers.getD (t + 1) defaultLayer) rp (P (t + 1))
                    (∑ u ∈ Finset.Ico (t + 1) hs.len, stepTermR sh16 hs P u) := by
                  have h := ih (by omega) rp (by rw [ht1_eq]; exact hrp) (fun _ => by rw [ht1_eq]; exact ⟨hzp0, hzp1⟩)
                  rwa [ht1_eq] at h
                have hXc := hXcov t (by omega)
                have hXn := hXcov (t + 1) (by omega)
                have hsp := hV.2.2.2.2.2.2.2.2 t (by omega)
                have htr := checkTransition_sound (hchk t ht_lt)
                  hXc.2.2.1 hXc.2.2.2 hXn.2.2.1 hXn.2.2.2
                  hsp.2.2.1 hsp.2.2.2.2.2.1 hr hrp hzp0' hzp1'
                  (by
                    intro he
                    by_cases ht0 : 0 < t
                    · have hzr := hz_r ht0
                      have hlov := hsp.2.2.2.2.2.2.2.2 ht0 he
                      rw [sub_div]; linarith
                    · have h0 : t = 0 := by omega
                      have hf := hsp.2.2.2.2.2.2.2.1 h0
                      rw [hf] at he; cases he)
                  hnxt
                simpa [stepTermR, add_assoc] using htr
            -- Instantiate `hbwd` at `d = hs.len - 1` (`t = 0`), `r = 0`!
            have h0_eq : hs.len - 1 - (hs.len - 1) = 0 := by omega
            simp only [topOk, Bool.and_eq_true, decide_eq_true_eq] at htop_t
            have hLH0 := hbwd (hs.len - 1) (by omega) 0 (by rw [h0_eq]; dsimp [lay0] at htop_t; omega) (fun h => by omega)
            rw [h0_eq] at hLH0
            have hrange : Finset.Ico 0 hs.len = Finset.range hs.len := by
              ext x; simp [Finset.mem_range]
            rw [hrange] at hLH0
            obtain ⟨y0, hy0_eq, hy0_le⟩ := hLH0
            have hXc0 := hXcov 0 (by omega)
            obtain ⟨i, hi, hiLo, hiHi⟩ := find_bracket_of_strictSorted hXc0.1 hXc0.2.2.1 hXc0.2.2.2
            have hstep0 := hy0_le i hi hiLo hiHi
            have htop2 := htop_t.2
            dsimp only [lay0] at htop2
            rw [hy0_eq] at htop2
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at htop2
            have hseg := evalSegR_le_const (strictSorted_lt hXc0.1 hi) hiLo hiHi
              (htop2.2 i (by omega)) (htop2.2 (i + 1) (by omega))
            exact hstep0.trans hseg

/-! ### 4.4 Master `Dm-2HKZ` Bellman Verifier & Soundness (`checkW8BellmanCert_sound`) -/

/-- CE-table-agnostic `Dm-2HKZ` block hypotheses covering BOTH `W6Top34BlockHyp` (`d ≤ 160`)
    and Wave-8 `CE180` blocks (`d ≤ 180`), BOTH TOP (`pTot = 0`) and INNER (`t`-buckets)! -/
structure W8Dm2HkzHyp (lnGbHi lnGbLo : Nat → Nat)
    (s m : Nat) (lnBdryQ24 lnLovQ24 : Int)
    (pTotLoQ24 pTotHiQ24 splitUQ24 : Int) (z : Nat → ℝ) : Prop where
  hm_ge : 1 ≤ m
  hm_lt : m < s
  hprefix : ∀ r, 1 ≤ r → r < s →
    -(∑ j ∈ Finset.Ico 0 r, z j) ≤
      ((r : Int) * ((lnGbHi r : Int) + EPS_TOP_Q24 - ((lnGbLo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)
  hsplit_U :
    ((s - m : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) -
    (m : ℝ) * (∑ j ∈ Finset.Ico m s, z j) ≤ ((s : Int) * splitUQ24 : ℝ) / (D24 : ℝ)
  hlov_lo : ∀ i < m - 1, z i - z (i + 1) ≤ (lnLovQ24 : ℝ) / (D24 : ℝ)
  hlov_hi : ∀ i, m ≤ i → i < s - 1 → z i - z (i + 1) ≤ (lnLovQ24 : ℝ) / (D24 : ℝ)
  hce_lo : ∀ i < m - 1, ∀ k, 2 ≤ k → i + k ≤ m →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbHi k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hce_hi : ∀ i, m ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbHi k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hbdry : z (m - 1) - z m ≤ (lnBdryQ24 : ℝ) / (D24 : ℝ)
  htot_lo : (pTotLoQ24 : ℝ) / (D24 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 s, z j
  htot_hi : ∑ j ∈ Finset.Ico 0 s, z j ≤ (pTotHiQ24 : ℝ) / (D24 : ℝ)

/-- Convert `W6Top34BlockHyp` directly into `W8Dm2HkzHyp`! -/
theorem W8Dm2HkzHyp.ofTop34 {s b_prev m T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6Top34BlockHyp s b_prev m T_inner z) :
    W8Dm2HkzHyp lnGbCENat160 lnGbCENat160Lo s m LN_BDRY34_Q24 LN_LOVASZ_Q24
      0 0 ((gsIterUQ24 s b_prev T_inner).getD m 0 : Int) z where
  hm_ge := hyp.hm_bounds.1
  hm_lt := hyp.hm_bounds.2
  hprefix := hyp.hprefix
  hsplit_U := hyp.hsplit_U
  hlov_lo := hyp.hlovasz_lo
  hlov_hi := hyp.hlovasz_hi
  hce_lo := hyp.hce_lo
  hce_hi := hyp.hce_hi
  hbdry := hyp.hbdry34
  htot_lo := by rw [hyp.htop_sum]; simp
  htot_hi := by rw [hyp.htop_sum]; simp

/-- One `P_m` interval bin `[pmLo16, pmHi16]` of a Wave-8 Bellman certificate. -/
structure BellmanBinCert where
  pmLo16     : Int
  pmHi16     : Int
  cInt       : Nat
  lnCDivPiLo : Nat
  lnCDivPiHi : Nat
  lamN       : Int
  lamD       : Int
  h1Val16    : Int
  h2Val16    : Int
  h1Layers   : Option (Array BellmanLayer)
  h2Layers   : Option (Array BellmanLayer)

/-- Complete Wave-8 Bellman certificate covering `P_m ∈ [pmGlobalLo16, pmGlobalHi16]`. -/
structure W8BellmanCert where
  s        : Nat
  m        : Nat
  jStart   : Nat
  boundQ24 : Nat
  bins     : Array BellmanBinCert

/-- Exact prefix lower bound `L[r]` in Q16 (`L[0] = 0`, `L[s] = pTotLo16`). -/
def prefLo16Of (lnGbHi lnGbLo : Nat → Nat) (s : Nat) (pTotLoQ24 : Int) (r : Nat) : Int :=
  if r = 0 then 0
  else if r < s then
    q24ToQ16Floor ((r : Int) * (((lnGbLo s : Int) + EPS_TOP_LO_Q24) - ((lnGbHi r : Int) + EPS_TOP_Q24)))
  else q24ToQ16Floor pTotLoQ24

/-- Deterministic Half-1 `HalfSpec` (`[0, m)`, `P_0 = 0`, `P_m ∈ [pmLo16, pmHi16]`). -/
def mkHalf1Spec (lnGbHi lnGbLo : Nat → Nat) (s m jStart : Nat)
    (lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD : Int) : HalfSpec :=
  let lov16 := q24ToQ16Ceil lnLovQ24
  let prefLo := Array.ofFn (n := m + 1) fun t =>
    if t.1 = m then max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)
    else prefLo16Of lnGbHi lnGbLo s pTotLoQ24 t.1
  let specs := Array.ofFn (n := m) fun t =>
    let k := t.1
    let rem := m - k
    let lStep : AffLine :=
      if k = 0 then ⟨0, 1, prefLo.getD 1 0⟩
      else ⟨(k + 1 : Int), (k : Int), -(hkzTailRhs16 lnGbHi (k + 1))⟩
    let uStep : AffLine :=
      if rem ≤ 1 then ⟨0, 1, pmHi16⟩
      else
        let lg16 := q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)
        ⟨(rem : Int) - 1, (rem : Int), pmHi16 + (rem : Int) * lg16⟩
    let (lN, lD) := if k + 1 = m then (-lamN, lamD) else (0, 1)
    ⟨lStep, uStep, decide (0 < k), lov16, decide (jStart ≤ k), lN, lD⟩
  ⟨m, specs, prefLo, 0, 0, pmLo16, pmHi16⟩

/-- Deterministic Half-2 `HalfSpec` (`[m, s)`, `P_m ∈ [pmLo16, pmHi16]`, `P_s ∈ [pTotLo16, pTotHi16]`). -/
def mkHalf2Spec (lnGbHi lnGbLo : Nat → Nat) (s m jStart : Nat)
    (lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD : Int) : HalfSpec :=
  let bp := s - m
  let lov16 := q24ToQ16Ceil lnLovQ24
  let bdry16 := q24ToQ16Ceil lnBdryQ24
  let pTotLo16 := q24ToQ16Floor pTotLoQ24
  let pTotHi16 := q24ToQ16Ceil pTotHiQ24
  let tailM := hkzTailRhs16 lnGbHi m
  let prefLo := Array.ofFn (n := bp + 1) fun t =>
    if t.1 = 0 then max pmLo16 (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m)
    else prefLo16Of lnGbHi lnGbLo s pTotLoQ24 (m + t.1)
  let specs := Array.ofFn (n := bp) fun t =>
    let k := t.1
    let rem := bp - k
    let lStep : AffLine :=
      if k = 0 then ⟨(m + 1 : Int), (m : Int), -(tailM + (m : Int) * bdry16)⟩
      else ⟨(k + 1 : Int), (k : Int), -(pmHi16 + hkzTailRhs16 lnGbHi (k + 1))⟩
    let uStep : AffLine :=
      if rem ≤ 1 then ⟨0, 1, pTotHi16⟩
      else
        let lg16 := q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)
        ⟨(rem : Int) - 1, (rem : Int), pTotHi16 + (rem : Int) * lg16⟩
    let (lN, lD) := if k = 0 then (lamN, lamD) else (0, 1)
    ⟨lStep, uStep, decide (0 < k), lov16, decide (jStart ≤ m + k), lN, lD⟩
  ⟨bp, specs, prefLo, pmLo16, pmHi16, pTotLo16, pTotHi16⟩

/-- Master pure-`Int` verifier for a complete Wave-8 `Dm-2HKZ` Bellman certificate! -/
def checkW8BellmanCert (lnGbHi lnGbLo : Nat → Nat)
    (lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 : Int)
    (cert : W8BellmanCert) : Bool :=
  let s := cert.s
  let m := cert.m
  if !(decide (1 ≤ m) && decide (m < s) && decide (0 < cert.bins.size)) then false
  else
    let pmGlobalLo16 := prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
    let pmGlobalHi16 := q24ToQ16Ceil (splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int))
    let bdry16 := q24ToQ16Ceil lnBdryQ24
    let b0 := cert.bins.getD 0 ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩
    let bLast := cert.bins.getD (cert.bins.size - 1) ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩
    let coverOk :=
      decide (b0.pmLo16 ≤ pmGlobalLo16) &&
      decide (pmGlobalHi16 ≤ bLast.pmHi16) &&
      (List.range (cert.bins.size - 1)).all fun idx =>
        let bi := cert.bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩
        let bj := cert.bins.getD (idx + 1) ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩
        decide (bj.pmLo16 ≤ bi.pmHi16)
    if !coverOk then false
    else
      (List.range cert.bins.size).all fun idx =>
        let b := cert.bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩
        if !(decide (0 ≤ b.lamN) && decide (0 < b.lamD) && decide (b.pmLo16 ≤ b.pmHi16) &&
             lnCDivPiFast b.cInt b.lnCDivPiLo b.lnCDivPiHi) then false
        else
          let sh16 := q24ToQ16Ceil (lgsRHiQ24 - (b.lnCDivPiLo : Int))
          let tot16 := (b.cInt : Int) * (D16 : Int) + ceilDiv (b.lamN * bdry16) b.lamD + b.h1Val16 + b.h2Val16
          if !(decide ((S24 : Int) * tot16 ≤ (cert.boundQ24 : Int))) then false
          else
            let hs1 := mkHalf1Spec lnGbHi lnGbLo s m cert.jStart lnLovQ24 pTotLoQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD
            let hs2 := mkHalf2Spec lnGbHi lnGbLo s m cert.jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD
            checkHalfCertQ16 sh16 hs1 b.h1Val16 b.h1Layers &&
            checkHalfCertQ16 sh16 hs2 b.h2Val16 b.h2Layers

/-! ### 4.5 Soundness Bridge: `lnCDivPiFast` + `Half1` + `Half2` → `checkW8BellmanCert_sound` -/

theorem log_theta3_le_psiHatR_of_lnCDivPi {c Llo Lhi : Nat} {lgsRHiQ24 : Int} {lgsR zu : ℝ}
    (hln : lnCDivPiFast c Llo Lhi = true)
    (hlgs : lgsR ≤ (lgsRHiQ24 : ℝ) / (D24 : ℝ)) :
    0 < c ∧
    Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - zu)))) ≤
      psiHatR ((q24ToQ16Ceil (lgsRHiQ24 - (Llo : Int)) : ℝ) / (D16 : ℝ) - zu) := by
  have ⟨hc4, _, hlnHi⟩ := lnCDivPiCheck_sound (lnCDivPiFast_sound hln)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq : (c : ℝ) * Real.exp (-(lgsR - zu)) =
      Real.pi * Real.exp (-(lgsR + Real.log (Real.pi / (c : ℝ)) - zu)) := by
    rw [show -(lgsR + Real.log (Real.pi / (c : ℝ)) - zu) =
        (-Real.log (Real.pi / (c : ℝ))) + (-(lgsR - zu)) by ring]
    rw [Real.exp_add, Real.exp_neg (Real.log (Real.pi / (c : ℝ))), Real.exp_log (div_pos hpi_pos hc_pos)]
    field_simp [hpi_pos.ne', hc_pos.ne']
  rw [heq]
  have harg : lgsR + Real.log (Real.pi / (c : ℝ)) - zu ≤
      (q24ToQ16Ceil (lgsRHiQ24 - (Llo : Int)) : ℝ) / (D16 : ℝ) - zu := by
    have hq := le_q24ToQ16Ceil (lgsRHiQ24 - (Llo : Int))
    push_cast at hq
    have hD24_eq : (D24 : ℝ) = 16777216 := by unfold D24; norm_num
    rw [hD24_eq] at hq hlgs
    rw [sub_div] at hq
    linarith
  have hmono : Real.log (theta3 (Real.pi * Real.exp (-(lgsR + Real.log (Real.pi / (c : ℝ)) - zu)))) ≤
      Real.log (theta3 (Real.pi * Real.exp (-((q24ToQ16Ceil (lgsRHiQ24 - (Llo : Int)) : ℝ) / (D16 : ℝ) - zu)))) :=
    log_theta3_pi_exp_mono_w8 (by linarith)
  exact ⟨by omega, hmono.trans (log_theta3_le_psiHatR _)⟩

private theorem find_bin_cover {bins : Array BellmanBinCert} {x : ℝ}
    (hsz : 0 < bins.size)
    (hlo : ((bins.getD 0 ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmLo16 : ℝ) / (D16 : ℝ) ≤ x)
    (hhi : x ≤ ((bins.getD (bins.size - 1) ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16 : ℝ) / (D16 : ℝ))
    (hadj : ∀ idx < bins.size - 1,
      (bins.getD (idx + 1) ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmLo16 ≤
      (bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16) :
    ∃ idx < bins.size,
      ((bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmLo16 : ℝ) / (D16 : ℝ) ≤ x ∧
      x ≤ ((bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16 : ℝ) / (D16 : ℝ) := by
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  suffices h : ∀ k < bins.size,
      ((bins.getD 0 ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmLo16 : ℝ) / (D16 : ℝ) ≤ x →
      x ≤ ((bins.getD k ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16 : ℝ) / (D16 : ℝ) →
      ∃ idx ≤ k,
        ((bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmLo16 : ℝ) / (D16 : ℝ) ≤ x ∧
        x ≤ ((bins.getD idx ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16 : ℝ) / (D16 : ℝ) by
    obtain ⟨idx, hle, h1, h2⟩ := h (bins.size - 1) (by omega) hlo hhi
    exact ⟨idx, by omega, h1, h2⟩
  intro k
  induction k with
  | zero => intro _ hx0 hxk; exact ⟨0, le_refl 0, hx0, hxk⟩
  | succ j ih =>
    intro hjk hx0 hxk
    by_cases hle : x ≤ ((bins.getD j ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16 : ℝ) / (D16 : ℝ)
    · obtain ⟨idx, hidx, h1, h2⟩ := ih (by omega) hx0 hle
      exact ⟨idx, by omega, h1, h2⟩
    · have hcov : ((bins.getD (j + 1) ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmLo16 : ℝ) / (D16 : ℝ) ≤
          ((bins.getD j ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩).pmHi16 : ℝ) / (D16 : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hadj j (by omega)) hD16.le
      exact ⟨j + 1, le_refl _, by linarith, hxk⟩

theorem prefLo16Of_le {lnGbHi lnGbLo : Nat → Nat} {s m : Nat}
    {lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 : Int} {z : Nat → ℝ}
    (hyp : W8Dm2HkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    {r : Nat} (hr : r ≤ s) :
    (prefLo16Of lnGbHi lnGbLo s pTotLoQ24 r : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 r, z j := by
  unfold prefLo16Of
  by_cases hr0 : r = 0
  · subst hr0; simp
  · simp only [hr0, ↓reduceIte]
    by_cases hrs : r < s
    · simp only [hrs, ↓reduceIte]
      have hp := hyp.hprefix r (by omega) hrs
      have hfl := q24ToQ16Floor_le ((r : Int) * (((lnGbLo s : Int) + EPS_TOP_LO_Q24) - ((lnGbHi r : Int) + EPS_TOP_Q24)))
      have hneg : (((r : Int) * (((lnGbLo s : Int) + EPS_TOP_LO_Q24) - ((lnGbHi r : Int) + EPS_TOP_Q24)) : Int) : ℝ) / (D24 : ℝ) =
          -(((r : Int) * ((lnGbHi r : Int) + EPS_TOP_Q24 - ((lnGbLo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)) := by
        push_cast; ring
      linarith
    · have hrs_eq : r = s := by omega
      subst hrs_eq
      simp only [lt_irrefl, ↓reduceIte]
      exact (q24ToQ16Floor_le pTotLoQ24).trans hyp.htot_lo

theorem sum_ico_succ (z : Nat → ℝ) (a b : Nat) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a (b + 1), z j = (∑ j ∈ Finset.Ico a b, z j) + z b := by
  have hsp : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_insert (by simp), add_comm]

theorem sum_ico_split (z : Nat → ℝ) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ j ∈ Finset.Ico a c, z j = (∑ j ∈ Finset.Ico a b, z j) + ∑ j ∈ Finset.Ico b c, z j := by
  have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
  have hunion : Finset.Ico a c = Finset.Ico a b ∪ Finset.Ico b c := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]

theorem mkHalf1Spec_valid {lnGbHi lnGbLo : Nat → Nat} {s m jStart : Nat}
    {lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 pmLo16 pmHi16 lamN lamD : Int} {z : Nat → ℝ}
    (hyp : W8Dm2HkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    (hlamD : 0 < lamD)
    (hpmLo : (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j)
    (hpmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ)) :
    HalfSpecValid (mkHalf1Spec lnGbHi lnGbLo s m jStart lnLovQ24 pTotLoQ24 pmLo16 pmHi16 lamN lamD)
      (fun t => ∑ j ∈ Finset.Ico 0 t, z j) := by
  have hm1 := hyp.hm_ge
  have hms := hyp.hm_lt
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  unfold HalfSpecValid
  dsimp only [mkHalf1Spec]
  refine ⟨hm1, Array.size_ofFn, Array.size_ofFn,
    by simp, by simp, hpmLo, hpmHi, ?_, ?_⟩
  · intro t ht
    rw [getD_ofFn _ t 0 (by omega)]
    dsimp only
    by_cases htm : t = m
    · simp only [htm, ↓reduceIte]
      by_cases hmx : pmLo16 ≤ prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
      · rw [max_eq_right hmx]; exact prefLo16Of_le hyp (by omega)
      · rw [max_eq_left (by omega)]; exact hpmLo
    · simp only [htm, ↓reduceIte]; exact prefLo16Of_le hyp (by omega)
  · intro t ht
    rw [getD_ofFn _ t defaultStepSpec ht]
    dsimp only
    have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z j) - (∑ j ∈ Finset.Ico 0 t, z j) = z t := by
      rw [sum_ico_succ z 0 t (Nat.zero_le _)]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · split_ifs <;> (dsimp only; omega)
    · split_ifs <;> (dsimp only; omega)
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
        rw [getD_ofFn _ 1 0 (by omega)]
        dsimp only
        by_cases hm1' : 1 = m
        · simp only [hm1', ↓reduceIte]
          by_cases hmx : pmLo16 ≤ prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
          · rw [max_eq_right hmx]; exact hm1' ▸ prefLo16Of_le hyp (by omega)
          · rw [max_eq_left (by omega)]; exact hm1' ▸ hpmLo
        · simp only [hm1', ↓reduceIte]; exact prefLo16Of_le hyp (by omega)
      · simp only [ht0, ↓reduceIte, AffLine.evalR]
        have htail := hkz_tail_ineq_gen lnGbHi (a := 0) (L := t + 1) (by omega) (fun i _ hi2 k hk1 hk2 =>
          hyp.hce_lo i (by omega) k hk1 (by omega))
        simp only [Nat.zero_add, Nat.add_sub_cancel] at htail
        have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        rw [← hdiff] at htail
        have h1 : ((t + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) -
            (hkzTailRhs16 lnGbHi (t + 1) : ℝ) / (D16 : ℝ) ≤
            (t : ℝ) * (∑ j ∈ Finset.Ico 0 (t + 1), z j) := by
          push_cast at htail ⊢
          have hexp : ((t : ℝ) + 1) * (∑ j ∈ Finset.Ico 0 (t + 1), z j - ∑ j ∈ Finset.Ico 0 t, z j) =
              (t : ℝ) * ∑ j ∈ Finset.Ico 0 (t + 1), z j + ∑ j ∈ Finset.Ico 0 (t + 1), z j -
              ((t : ℝ) + 1) * ∑ j ∈ Finset.Ico 0 t, z j := by ring
          linarith [htail, hexp]
        have h2 := div_le_div_of_nonneg_right h1 htR.le
        rw [mul_div_cancel_left₀ _ htR.ne'] at h2
        have hrew : (((t + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) -
            (hkzTailRhs16 lnGbHi (t + 1) : ℝ) / (D16 : ℝ)) / (t : ℝ) =
            (((t + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) +
            ((-(hkzTailRhs16 lnGbHi (t + 1)) : Int) : ℝ) / (D16 : ℝ)) / ((t : Int) : ℝ) := by
          push_cast; field_simp [htR.ne', hD16.ne']; ring
        linarith
    · split_ifs <;> (dsimp only; omega)
    · split_ifs <;> (dsimp only; omega)
    · by_cases hrem : m - t ≤ 1
      · have hte : t + 1 = m := by omega
        simp only [hrem, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
        rw [hte]; exact hpmHi
      · simp only [hrem, ↓reduceIte, AffLine.evalR]
        set rem := m - t
        have hrem_ge2 : 2 ≤ rem := by omega
        have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast (by omega : 0 < rem)
        have hce := hyp.hce_lo t (by omega) rem hrem_ge2 (by omega)
        have hsp := sum_ico_split z 0 (t + 1) m (by omega) (by omega)
        have hidx : t + rem = m := by omega
        rw [hidx] at hce
        have hlg := le_q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)
        have hce' : ((rem - 1 : Nat) : ℝ) * z t - (∑ j ∈ Finset.Ico (t + 1) m, z j) ≤
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hlg hremR.le
          have hr : (rem : ℝ) * ((((lnGbHi rem : Int) + EPS_FP_Q24 : Int) : ℝ) / (D24 : ℝ)) =
              (((rem : Int) * ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) := by
            push_cast; ring
          linarith
        have hmain : (rem : ℝ) * (∑ j ∈ Finset.Ico 0 (t + 1), z j) ≤
            (((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) +
            (pmHi16 : ℝ) / (D16 : ℝ) +
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
          have hcast : ((rem - 1 : Nat) : ℝ) = (rem : ℝ) - 1 := by
            have : (rem - 1 : Nat) + 1 = rem := by omega
            have : ((rem - 1 : Nat) : ℝ) + 1 = (rem : ℝ) := by exact_mod_cast this
            linarith
          have hcast2 : (((rem : Int) - 1 : Int) : ℝ) = (rem : ℝ) - 1 := by push_cast; ring
          rw [hcast, ← hdiff] at hce'
          rw [hcast2]
          have hexp : ((rem : ℝ) - 1) * (∑ j ∈ Finset.Ico 0 (t + 1), z j - ∑ j ∈ Finset.Ico 0 t, z j) =
              (rem : ℝ) * ∑ j ∈ Finset.Ico 0 (t + 1), z j - ∑ j ∈ Finset.Ico 0 (t + 1), z j -
              ((rem : ℝ) - 1) * ∑ j ∈ Finset.Ico 0 t, z j := by ring
          linarith [hexp, hce', hsp, hpmHi]
        have hdiv := div_le_div_of_nonneg_right hmain hremR.le
        rw [mul_div_cancel_left₀ _ hremR.ne'] at hdiv
        have hrew : ((((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) +
            (pmHi16 : ℝ) / (D16 : ℝ) +
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ))) / (rem : ℝ) =
            ((((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 t, z j) +
            ((pmHi16 + (rem : Int) * q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : Int) : ℝ) / (D16 : ℝ)) / ((rem : Int) : ℝ) := by
          push_cast; field_simp [hremR.ne', hD16.ne']; ring
        linarith
    · split_ifs <;> (dsimp only; omega)
    · intro ht0; subst ht0; rfl
    · intro ht0 _
      have hdiff_prev : (∑ j ∈ Finset.Ico 0 t, z j) - (∑ j ∈ Finset.Ico 0 (t - 1), z j) = z (t - 1) := by
        have hsum := sum_ico_succ z 0 (t - 1) (Nat.zero_le _)
        rw [show t - 1 + 1 = t by omega] at hsum
        linarith
      rw [hdiff_prev, hdiff]
      have hlv := hyp.hlov_lo (t - 1) (by omega)
      have h1 : t - 1 + 1 = t := by omega
      rw [h1] at hlv
      exact hlv.trans (le_q24ToQ16Ceil lnLovQ24)

theorem mkHalf2Spec_valid {lnGbHi lnGbLo : Nat → Nat} {s m jStart : Nat}
    {lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 pmLo16 pmHi16 lamN lamD : Int} {z : Nat → ℝ}
    (hyp : W8Dm2HkzHyp lnGbHi lnGbLo s m lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    (hlamD : 0 < lamD)
    (hpmLo : (pmLo16 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 m, z j)
    (hpmHi : ∑ j ∈ Finset.Ico 0 m, z j ≤ (pmHi16 : ℝ) / (D16 : ℝ)) :
    HalfSpecValid (mkHalf2Spec lnGbHi lnGbLo s m jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 pmLo16 pmHi16 lamN lamD)
      (fun t => ∑ j ∈ Finset.Ico 0 (m + t), z j) := by
  have hm1 := hyp.hm_ge
  have hms := hyp.hm_lt
  have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
  have htotLo16 : (q24ToQ16Floor pTotLoQ24 : ℝ) / (D16 : ℝ) ≤ ∑ j ∈ Finset.Ico 0 (m + (s - m)), z j := by
    rw [show m + (s - m) = s by omega]
    exact (q24ToQ16Floor_le pTotLoQ24).trans hyp.htot_lo
  have htotHi16 : ∑ j ∈ Finset.Ico 0 (m + (s - m)), z j ≤ (q24ToQ16Ceil pTotHiQ24 : ℝ) / (D16 : ℝ) := by
    rw [show m + (s - m) = s by omega]
    exact hyp.htot_hi.trans (le_q24ToQ16Ceil pTotHiQ24)
  unfold HalfSpecValid
  dsimp only [mkHalf2Spec]
  refine ⟨by omega, Array.size_ofFn, Array.size_ofFn,
    by simpa using hpmLo, by simpa using hpmHi, htotLo16, htotHi16, ?_, ?_⟩
  · intro t ht
    rw [getD_ofFn _ t 0 (by omega)]
    dsimp only
    by_cases ht0 : t = 0
    · subst ht0; simp only [↓reduceIte, Nat.add_zero]
      by_cases hmx : pmLo16 ≤ prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
      · rw [max_eq_right hmx]; exact prefLo16Of_le hyp (by omega)
      · rw [max_eq_left (by omega)]; exact hpmLo
    · simp only [ht0, ↓reduceIte]; exact prefLo16Of_le hyp (by omega)
  · intro t ht
    rw [getD_ofFn _ t defaultStepSpec ht]
    dsimp only
    have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j) = z (m + t) := by
      rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · split_ifs <;> (dsimp only; omega)
    · split_ifs <;> (dsimp only; omega)
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte, Nat.add_zero, AffLine.evalR]
        simp only [Nat.zero_add, Nat.add_zero] at hdiff
        have htailM := hkz_tail_ineq_gen lnGbHi (a := 0) (L := m) hm1 (fun i _ hi2 k hk1 hk2 =>
          hyp.hce_lo i (by omega) k hk1 (by omega))
        simp only [Nat.zero_add] at htailM
        have hbd := hyp.hbdry.trans (le_q24ToQ16Ceil lnBdryQ24)
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hzm : (∑ j ∈ Finset.Ico 0 m, z j) - (hkzTailRhs16 lnGbHi m : ℝ) / (D16 : ℝ) -
            (m : ℝ) * ((q24ToQ16Ceil lnBdryQ24 : ℝ) / (D16 : ℝ)) ≤ (m : ℝ) * z m := by
          have := mul_le_mul_of_nonneg_left hbd hmR.le
          linarith
        have h1 : ((m + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) -
            ((hkzTailRhs16 lnGbHi m + (m : Int) * q24ToQ16Ceil lnBdryQ24 : Int) : ℝ) / (D16 : ℝ) ≤
            (m : ℝ) * (∑ j ∈ Finset.Ico 0 (m + 1), z j) := by
          push_cast at hzm ⊢
          rw [← hdiff] at hzm
          have hexp : (m : ℝ) * (∑ j ∈ Finset.Ico 0 (m + 1), z j - ∑ j ∈ Finset.Ico 0 m, z j) =
              (m : ℝ) * ∑ j ∈ Finset.Ico 0 (m + 1), z j - (m : ℝ) * ∑ j ∈ Finset.Ico 0 m, z j := by ring
          have hadd : (hkzTailRhs16 lnGbHi m : ℝ) / (D16 : ℝ) +
              (m : ℝ) * ((q24ToQ16Ceil lnBdryQ24 : ℝ) / (D16 : ℝ)) =
              ((hkzTailRhs16 lnGbHi m : ℝ) + (m : ℝ) * (q24ToQ16Ceil lnBdryQ24 : ℝ)) / (D16 : ℝ) := by
            field_simp [hD16.ne']
          linarith [hexp, hzm, hadd]
        have hdiv := div_le_div_of_nonneg_right h1 hmR.le
        rw [mul_div_cancel_left₀ _ hmR.ne'] at hdiv
        have hrew : (((m + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) -
            ((hkzTailRhs16 lnGbHi m + (m : Int) * q24ToQ16Ceil lnBdryQ24 : Int) : ℝ) / (D16 : ℝ)) / (m : ℝ) =
            (((m + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) +
            ((-(hkzTailRhs16 lnGbHi m + (m : Int) * q24ToQ16Ceil lnBdryQ24) : Int) : ℝ) / (D16 : ℝ)) / ((m : Int) : ℝ) := by
          push_cast; field_simp [hmR.ne', hD16.ne']; ring
        linarith
      · simp only [ht0, ↓reduceIte, AffLine.evalR]
        have htail := hkz_tail_ineq_gen lnGbHi (a := m) (L := t + 1) (by omega) (fun i hi1 hi2 k hk1 hk2 =>
          hyp.hce_hi i hi1 (by omega) k hk1 (by omega))
        have hidx : m + (t + 1) - 1 = m + t := by omega
        rw [hidx] at htail
        have hsp := sum_ico_split z 0 m (m + (t + 1)) (Nat.zero_le _) (by omega)
        have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
        have h1 : ((t + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) -
            ((pmHi16 + hkzTailRhs16 lnGbHi (t + 1) : Int) : ℝ) / (D16 : ℝ) ≤
            (t : ℝ) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) := by
          push_cast at htail ⊢
          rw [← hdiff] at htail
          have hexp : ((t : ℝ) + 1) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ∑ j ∈ Finset.Ico 0 (m + t), z j) =
              (t : ℝ) * ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j + ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j -
              ((t : ℝ) + 1) * ∑ j ∈ Finset.Ico 0 (m + t), z j := by ring
          rw [add_div]
          linarith [hexp, hsp, hpmHi, htail]
        have hdiv := div_le_div_of_nonneg_right h1 htR.le
        rw [mul_div_cancel_left₀ _ htR.ne'] at hdiv
        have hrew : (((t + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) -
            ((pmHi16 + hkzTailRhs16 lnGbHi (t + 1) : Int) : ℝ) / (D16 : ℝ)) / (t : ℝ) =
            (((t + 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) +
            ((-(pmHi16 + hkzTailRhs16 lnGbHi (t + 1)) : Int) : ℝ) / (D16 : ℝ)) / ((t : Int) : ℝ) := by
          push_cast; field_simp [htR.ne', hD16.ne']; ring
        linarith
    · split_ifs <;> (dsimp only; omega)
    · split_ifs <;> (dsimp only; omega)
    · by_cases hrem : s - m - t ≤ 1
      · have hte : m + (t + 1) = s := by omega
        simp only [hrem, ↓reduceIte, AffLine.evalR, Int.cast_zero, zero_mul, zero_add, Int.cast_one, div_one]
        rw [hte]; exact hyp.htot_hi.trans (le_q24ToQ16Ceil pTotHiQ24)
      · simp only [hrem, ↓reduceIte, AffLine.evalR]
        set rem := s - m - t
        have hrem_ge2 : 2 ≤ rem := by omega
        have hremR : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast (by omega : 0 < rem)
        have hce := hyp.hce_hi (m + t) (by omega) (by omega) rem hrem_ge2 (by omega)
        have hidx1 : m + t + rem = s := by omega
        have hidx2 : m + t + 1 = m + (t + 1) := by omega
        rw [hidx1, hidx2] at hce
        have hsp := sum_ico_split z 0 (m + (t + 1)) s (Nat.zero_le _) (by omega)
        have hlg := le_q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24)
        have hce' : ((rem - 1 : Nat) : ℝ) * z (m + t) - (∑ j ∈ Finset.Ico (m + (t + 1)) s, z j) ≤
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hlg hremR.le
          have hr : (rem : ℝ) * ((((lnGbHi rem : Int) + EPS_FP_Q24 : Int) : ℝ) / (D24 : ℝ)) =
              (((rem : Int) * ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) := by
            push_cast; ring
          linarith
        have htot := hyp.htot_hi.trans (le_q24ToQ16Ceil pTotHiQ24)
        have hmain : (rem : ℝ) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) ≤
            (((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) +
            (q24ToQ16Ceil pTotHiQ24 : ℝ) / (D16 : ℝ) +
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ)) := by
          have hcast : ((rem - 1 : Nat) : ℝ) = (rem : ℝ) - 1 := by
            have : (rem - 1 : Nat) + 1 = rem := by omega
            have : ((rem - 1 : Nat) : ℝ) + 1 = (rem : ℝ) := by exact_mod_cast this
            linarith
          have hcast2 : (((rem : Int) - 1 : Int) : ℝ) = (rem : ℝ) - 1 := by push_cast; ring
          rw [hcast, ← hdiff] at hce'
          rw [hcast2]
          have hexp : ((rem : ℝ) - 1) * (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ∑ j ∈ Finset.Ico 0 (m + t), z j) =
              (rem : ℝ) * ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j - ∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j -
              ((rem : ℝ) - 1) * ∑ j ∈ Finset.Ico 0 (m + t), z j := by ring
          linarith [hexp, hce', hsp, htot]
        have hdiv := div_le_div_of_nonneg_right hmain hremR.le
        rw [mul_div_cancel_left₀ _ hremR.ne'] at hdiv
        have hrew : ((((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) +
            (q24ToQ16Ceil pTotHiQ24 : ℝ) / (D16 : ℝ) +
            (rem : ℝ) * ((q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : ℝ) / (D16 : ℝ))) / (rem : ℝ) =
            ((((rem : Int) - 1 : Int) : ℝ) * (∑ j ∈ Finset.Ico 0 (m + t), z j) +
            ((q24ToQ16Ceil pTotHiQ24 + (rem : Int) * q24ToQ16Ceil ((lnGbHi rem : Int) + EPS_FP_Q24) : Int) : ℝ) / (D16 : ℝ)) / ((rem : Int) : ℝ) := by
          push_cast; field_simp [hremR.ne', hD16.ne']; ring
        linarith
    · split_ifs <;> (dsimp only; omega)
    · intro ht0; subst ht0; rfl
    · intro ht0 _
      have hdiff_prev : (∑ j ∈ Finset.Ico 0 (m + t), z j) - (∑ j ∈ Finset.Ico 0 (m + (t - 1)), z j) = z (m + (t - 1)) := by
        have hsum := sum_ico_succ z 0 (m + (t - 1)) (Nat.zero_le _)
        rw [show m + (t - 1) + 1 = m + t by omega] at hsum
        linarith
      rw [hdiff_prev, hdiff]
      have hlv := hyp.hlov_hi (m + (t - 1)) (by omega) (by omega)
      have h1 : m + (t - 1) + 1 = m + t := by omega
      rw [h1] at hlv
      exact hlv.trans (le_q24ToQ16Ceil lnLovQ24)

/-- MASTER SOUNDNESS THEOREM for Wave-8 Q16 1D/2D Continuous-PWL Bellman Certificates!
    Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/
theorem checkW8BellmanCert_sound {lnGbHi lnGbLo : Nat → Nat}
    {lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 : Int}
    {cert : W8BellmanCert} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Dm2HkzHyp lnGbHi lnGbLo cert.s cert.m lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 z)
    (hlgs : lgsR ≤ (lgsRHiQ24 : ℝ) / (D24 : ℝ))
    (hchk : checkW8BellmanCert lnGbHi lnGbLo lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 splitUQ24 lgsRHiQ24 cert = true) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.Ico cert.jStart cert.s,
        Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (cert.boundQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkW8BellmanCert at hchk
  set s := cert.s
  set m := cert.m
  by_cases hpre : (decide (1 ≤ m) && decide (m < s) && decide (0 < cert.bins.size)) = false
  · simp only [hpre, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  · have hpre_t : (decide (1 ≤ m) && decide (m < s) && decide (0 < cert.bins.size)) = true := by
      cases h : (decide (1 ≤ m) && decide (m < s) && decide (0 < cert.bins.size)) <;> simp_all
    simp only [hpre_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre_t
    set pmGlobalLo16 := prefLo16Of lnGbHi lnGbLo s pTotLoQ24 m
    set pmGlobalHi16 := q24ToQ16Ceil (splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int))
    set bdry16 := q24ToQ16Ceil lnBdryQ24
    set defBin : BellmanBinCert := ⟨0, 0, 4, 0, 0, 0, 1, 0, 0, none, none⟩
    set coverOk :=
      decide ((cert.bins.getD 0 defBin).pmLo16 ≤ pmGlobalLo16) &&
      decide (pmGlobalHi16 ≤ (cert.bins.getD (cert.bins.size - 1) defBin).pmHi16) &&
      (List.range (cert.bins.size - 1)).all fun idx =>
        decide ((cert.bins.getD (idx + 1) defBin).pmLo16 ≤ (cert.bins.getD idx defBin).pmHi16)
    by_cases hcov : coverOk = false
    · simp only [hcov, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
    · have hcov_t : coverOk = true := by cases h : coverOk <;> simp_all
      simp only [hcov_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_range] at hchk
      simp only [coverOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcov_t
      have hD16 : (0 : ℝ) < (D16 : ℝ) := by unfold D16; positivity
      have hD24 : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
      -- Prove `P_m ∈ [pmGlobalLo16 / D16, pmGlobalHi16 / D16]`!
      set Pm := ∑ j ∈ Finset.Ico 0 m, z j
      have hPmLo : (pmGlobalLo16 : ℝ) / (D16 : ℝ) ≤ Pm := prefLo16Of_le hyp (by omega)
      have hPmHi : Pm ≤ (pmGlobalHi16 : ℝ) / (D16 : ℝ) := by
        have hsp := sum_ico_split z 0 m s (Nat.zero_le _) (by omega)
        have hu := hyp.hsplit_U
        have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hmR : (0 : ℝ) ≤ (m : ℝ) := by positivity
        have hcast : ((s - m : Nat) : ℝ) = (s : ℝ) - (m : ℝ) := by
          have : (s - m) + m = s := by omega
          have : ((s - m : Nat) : ℝ) + (m : ℝ) = (s : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast] at hu
        have h1 : (s : ℝ) * Pm ≤ (m : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) + ((s : Int) * splitUQ24 : ℝ) / (D24 : ℝ) := by
          have hsp' : ∑ j ∈ Finset.Ico 0 s, z j = Pm + ∑ j ∈ Finset.Ico m s, z j := hsp
          nlinarith [hu, hsp']
        have h2 : (m : ℝ) * (∑ j ∈ Finset.Ico 0 s, z j) ≤ (m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hyp.htot_hi hmR
        have h3 : Pm ≤ (splitUQ24 : ℝ) / (D24 : ℝ) + ((m : ℝ) * (pTotHiQ24 : ℝ) / (s : ℝ)) / (D24 : ℝ) := by
          have h12 : (s : ℝ) * Pm ≤ (m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) + ((s : Int) * splitUQ24 : ℝ) / (D24 : ℝ) :=
            h1.trans (add_le_add h2 (le_refl _))
          have hdiv := div_le_div_of_nonneg_right h12 hsR.le
          rw [mul_div_cancel_left₀ _ hsR.ne'] at hdiv
          have hrew : ((m : ℝ) * ((pTotHiQ24 : ℝ) / (D24 : ℝ)) + ((s : Int) * splitUQ24 : ℝ) / (D24 : ℝ)) / (s : ℝ) =
              (splitUQ24 : ℝ) / (D24 : ℝ) + ((m : ℝ) * (pTotHiQ24 : ℝ) / (s : ℝ)) / (D24 : ℝ) := by
            push_cast; field_simp [hsR.ne', hD24.ne']; ring
          linarith
        have hc := real_le_ceilDiv (a := (m : Int) * pTotHiQ24) (b := (s : Int)) (by omega)
        have h4 : (splitUQ24 : ℝ) / (D24 : ℝ) + ((m : ℝ) * (pTotHiQ24 : ℝ) / (s : ℝ)) / (D24 : ℝ) ≤
            ((splitUQ24 + ceilDiv ((m : Int) * pTotHiQ24) (s : Int) : Int) : ℝ) / (D24 : ℝ) := by
          push_cast at hc ⊢
          rw [add_div]
          have := div_le_div_of_nonneg_right hc hD24.le
          linarith
        exact h3.trans (h4.trans (le_q24ToQ16Ceil _))
      -- Find active bin `idx` covering `Pm`!
      obtain ⟨idx, hidx, hbinLo, hbinHi⟩ := find_bin_cover hpre_t.2
        ((div_le_div_of_nonneg_right (by exact_mod_cast hcov_t.1.1) hD16.le).trans hPmLo)
        (hPmHi.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcov_t.1.2) hD16.le))
        hcov_t.2
      have hb_chk := hchk idx hidx
      set b := cert.bins.getD idx defBin
      by_cases hmeta : (decide (0 ≤ b.lamN) && decide (0 < b.lamD) && decide (b.pmLo16 ≤ b.pmHi16) &&
           lnCDivPiFast b.cInt b.lnCDivPiLo b.lnCDivPiHi) = false
      · simp only [hmeta, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hb_chk
      · have hmeta_t : (decide (0 ≤ b.lamN) && decide (0 < b.lamD) && decide (b.pmLo16 ≤ b.pmHi16) &&
             lnCDivPiFast b.cInt b.lnCDivPiLo b.lnCDivPiHi) = true := by
          cases h : (decide (0 ≤ b.lamN) && decide (0 < b.lamD) && decide (b.pmLo16 ≤ b.pmHi16) &&
             lnCDivPiFast b.cInt b.lnCDivPiLo b.lnCDivPiHi) <;> simp_all
        simp only [hmeta_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb_chk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta_t
        set sh16 := q24ToQ16Ceil (lgsRHiQ24 - (b.lnCDivPiLo : Int))
        set tot16 := (b.cInt : Int) * (D16 : Int) + ceilDiv (b.lamN * bdry16) b.lamD + b.h1Val16 + b.h2Val16
        by_cases htot : decide ((S24 : Int) * tot16 ≤ (cert.boundQ24 : Int)) = false
        · simp only [htot, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hb_chk
        · have htot_t : decide ((S24 : Int) * tot16 ≤ (cert.boundQ24 : Int)) = true := by
            cases h : decide ((S24 : Int) * tot16 ≤ (cert.boundQ24 : Int)) <;> simp_all
          simp only [htot_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hb_chk
          have htot_le : (S24 : Int) * tot16 ≤ (cert.boundQ24 : Int) := of_decide_eq_true htot_t
          -- Invoke Half-1 and Half-2 soundness!
          have hs1V := mkHalf1Spec_valid (jStart := cert.jStart) (lamN := b.lamN) (lamD := b.lamD) hyp hmeta_t.1.1.2 hbinLo hbinHi
          have hs2V := mkHalf2Spec_valid (jStart := cert.jStart) (lamN := b.lamN) (lamD := b.lamD) hyp hmeta_t.1.1.2 hbinLo hbinHi
          have hh1 := checkHalfCertQ16_sound hs1V hb_chk.1
          have hh2 := checkHalfCertQ16_sound hs2V hb_chk.2
          -- Rewrite Half-1 sum = `(∑_{u ∈ [jStart, m)} psiHat(sh16/D16 - z u)) - (lamN/lamD) * z (m - 1)`
          have hsum1 : ∑ t ∈ Finset.range m,
              stepTermR sh16 (mkHalf1Spec lnGbHi lnGbLo s m cert.jStart lnLovQ24 pTotLoQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD)
                (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
              (∑ u ∈ Finset.Ico cert.jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) -
              ((b.lamN : ℝ) / (b.lamD : ℝ)) * z (m - 1) := by
            have hterm : ∀ t ∈ Finset.range m,
                stepTermR sh16 (mkHalf1Spec lnGbHi lnGbLo s m cert.jStart lnLovQ24 pTotLoQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD)
                  (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t =
                (if cert.jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) +
                (if t = m - 1 then -((b.lamN : ℝ) / (b.lamD : ℝ)) * z (m - 1) else 0) := by
              intro t ht
              have ht_lt : t < m := Finset.mem_range.mp ht
              have hdiff : (∑ j ∈ Finset.Ico 0 (t + 1), z j) - (∑ j ∈ Finset.Ico 0 t, z j) = z t := by
                rw [sum_ico_succ z 0 t (Nat.zero_le _)]; ring
              unfold stepTermR mkHalf1Spec
              dsimp only
              rw [getD_ofFn _ t defaultStepSpec ht_lt]
              dsimp only
              simp only [decide_eq_true_eq]
              have harg : (sh16 : ℝ) / (D16 : ℝ) + (∑ j ∈ Finset.Ico 0 t, z j) -
                  (∑ j ∈ Finset.Ico 0 (t + 1), z j) = (sh16 : ℝ) / (D16 : ℝ) - z t := by linarith
              rw [harg, hdiff]
              by_cases hm1 : t + 1 = m
              · have hte : t = m - 1 := by omega
                simp only [hm1, ↓reduceIte]
                simp only [hte, ↓reduceIte]
                push_cast; ring
              · have hne : t ≠ m - 1 := by omega
                simp [hm1, hne]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
            have h1 : ∑ t ∈ Finset.range m, (if cert.jStart ≤ t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z t) else 0) =
                ∑ u ∈ Finset.Ico cert.jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
              rw [← Finset.sum_filter]
              congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            have h2 : ∑ t ∈ Finset.range m, (if t = m - 1 then -((b.lamN : ℝ) / (b.lamD : ℝ)) * z (m - 1) else 0) =
                -((b.lamN : ℝ) / (b.lamD : ℝ)) * z (m - 1) := by
              rw [Finset.sum_ite_eq' (Finset.range m) (m - 1)]
              simp [Finset.mem_range, show m - 1 < m by omega]
            rw [h1, h2]; ring
          -- Rewrite Half-2 sum = `(∑_{u ∈ [max jStart m, s)} psiHat(sh16/D16 - z u)) + (lamN/lamD) * z m`
          have hsum2 : ∑ t ∈ Finset.range (s - m),
              stepTermR sh16 (mkHalf2Spec lnGbHi lnGbLo s m cert.jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD)
                (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
              (∑ u ∈ Finset.Ico (max cert.jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
              ((b.lamN : ℝ) / (b.lamD : ℝ)) * z m := by
            have hterm : ∀ t ∈ Finset.range (s - m),
                stepTermR sh16 (mkHalf2Spec lnGbHi lnGbLo s m cert.jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD)
                  (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t =
                (if cert.jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) +
                (if t = 0 then ((b.lamN : ℝ) / (b.lamD : ℝ)) * z m else 0) := by
              intro t ht
              have ht_lt : t < s - m := Finset.mem_range.mp ht
              have hdiff : (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) - (∑ j ∈ Finset.Ico 0 (m + t), z j) = z (m + t) := by
                rw [show m + (t + 1) = (m + t) + 1 by omega, sum_ico_succ z 0 (m + t) (Nat.zero_le _)]; ring
              unfold stepTermR mkHalf2Spec
              dsimp only
              rw [getD_ofFn _ t defaultStepSpec ht_lt]
              dsimp only
              simp only [decide_eq_true_eq]
              have harg : (sh16 : ℝ) / (D16 : ℝ) + (∑ j ∈ Finset.Ico 0 (m + t), z j) -
                  (∑ j ∈ Finset.Ico 0 (m + (t + 1)), z j) = (sh16 : ℝ) / (D16 : ℝ) - z (m + t) := by linarith
              rw [harg, hdiff]
              by_cases ht0 : t = 0
              · subst ht0; simp
              · simp [ht0]
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
            have h1 : ∑ t ∈ Finset.range (s - m),
                (if cert.jStart ≤ m + t then psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z (m + t)) else 0) =
                ∑ u ∈ Finset.Ico (max cert.jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
              rw [← Finset.sum_filter]
              apply Finset.sum_bij (fun t _ => m + t)
              · intro t ht
                simp only [Finset.mem_filter, Finset.mem_range] at ht
                simp only [Finset.mem_Ico]; omega
              · intro t1 _ t2 _ h; omega
              · intro u hu
                simp only [Finset.mem_Ico] at hu
                refine ⟨u - m, ?_, by omega⟩
                simp only [Finset.mem_filter, Finset.mem_range]; omega
              · intro _ _; rfl
            have h2 : ∑ t ∈ Finset.range (s - m), (if t = 0 then ((b.lamN : ℝ) / (b.lamD : ℝ)) * z m else 0) =
                ((b.lamN : ℝ) / (b.lamD : ℝ)) * z m := by
              rw [Finset.sum_ite_eq' (Finset.range (s - m)) 0]
              simp [Finset.mem_range, show 0 < s - m by omega]
            rw [h1, h2]
          -- Combine `[jStart, m)` and `[max jStart m, s)` into `[jStart, s)`!
          have hsum_comb :
              (∑ u ∈ Finset.Ico cert.jStart m, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) +
              (∑ u ∈ Finset.Ico (max cert.jStart m) s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u)) =
              ∑ u ∈ Finset.Ico cert.jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) := by
            by_cases hjm : cert.jStart ≤ m
            · rw [max_eq_right hjm]; exact (sum_ico_split _ cert.jStart m s hjm (by omega)).symm
            · rw [max_eq_left (by omega)]
              have hemp : Finset.Ico cert.jStart m = ∅ := Finset.Ico_eq_empty (by omega)
              rw [hemp, Finset.sum_empty, zero_add]
          -- Boundary coupling: `(lamN / lamD) * (z (m - 1) - z m) ≤ ceilDiv(lamN * bdry16, lamD) / D16`
          have hbdry_term : ((b.lamN : ℝ) / (b.lamD : ℝ)) * (z (m - 1) - z m) ≤
              (ceilDiv (b.lamN * bdry16) b.lamD : ℝ) / (D16 : ℝ) := by
            have hlam_nn : (0 : ℝ) ≤ (b.lamN : ℝ) / (b.lamD : ℝ) :=
              div_nonneg (by exact_mod_cast hmeta_t.1.1.1) (by exact_mod_cast (by omega : 0 ≤ b.lamD))
            have h1 := mul_le_mul_of_nonneg_left (hyp.hbdry.trans (le_q24ToQ16Ceil lnBdryQ24)) hlam_nn
            have h2 := div_le_div_of_nonneg_right (real_le_ceilDiv (a := b.lamN * bdry16) hmeta_t.1.1.2) hD16.le
            have hrew : ((b.lamN : ℝ) / (b.lamD : ℝ)) * ((bdry16 : ℝ) / (D16 : ℝ)) =
                ((b.lamN * bdry16 : Int) : ℝ) / (b.lamD : ℝ) / (D16 : ℝ) := by
              push_cast; ring
            linarith
          -- Bound each `log (theta3 (...))` by `psiHatR (sh16 / D16 - z u)`!
          have hc_pos : 0 < b.cInt :=
            (log_theta3_le_psiHatR_of_lnCDivPi (zu := 0) hmeta_t.2 hlgs).1
          have hth_sum : ∑ u ∈ Finset.Ico cert.jStart s,
              Real.log (theta3 ((b.cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
              ∑ u ∈ Finset.Ico cert.jStart s, psiHatR ((sh16 : ℝ) / (D16 : ℝ) - z u) :=
            Finset.sum_le_sum fun u _ => (log_theta3_le_psiHatR_of_lnCDivPi (zu := z u) hmeta_t.2 hlgs).2
          have htotR : (b.cInt : ℝ) + (ceilDiv (b.lamN * bdry16) b.lamD : ℝ) / (D16 : ℝ) +
              (b.h1Val16 : ℝ) / (D16 : ℝ) + (b.h2Val16 : ℝ) / (D16 : ℝ) ≤
              (cert.boundQ24 : ℝ) / (D24 : ℝ) := by
            have h1 : ((S24 : Int) * tot16 : ℝ) ≤ (cert.boundQ24 : ℝ) := by exact_mod_cast htot_le
            have h2 : (tot16 : ℝ) / (D16 : ℝ) ≤ (cert.boundQ24 : ℝ) / (D24 : ℝ) := by
              unfold S24 at h1; unfold D16 D24; norm_num at h1 ⊢; linarith
            have h3 : (tot16 : ℝ) / (D16 : ℝ) = (b.cInt : ℝ) +
                (ceilDiv (b.lamN * bdry16) b.lamD : ℝ) / (D16 : ℝ) +
                (b.h1Val16 : ℝ) / (D16 : ℝ) + (b.h2Val16 : ℝ) / (D16 : ℝ) := by
              dsimp only [tot16]; push_cast; field_simp [hD16.ne']
            linarith
          refine ⟨b.cInt, hc_pos, ?_⟩
          dsimp only [mkHalf1Spec] at hh1
          dsimp only [mkHalf2Spec] at hh2
          change ∑ t ∈ Finset.range m,
              stepTermR sh16 (mkHalf1Spec lnGbHi lnGbLo s m cert.jStart lnLovQ24 pTotLoQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD)
                (fun k => ∑ j ∈ Finset.Ico 0 k, z j) t ≤ (b.h1Val16 : ℝ) / (D16 : ℝ) at hh1
          change ∑ t ∈ Finset.range (s - m),
              stepTermR sh16 (mkHalf2Spec lnGbHi lnGbLo s m cert.jStart lnBdryQ24 lnLovQ24 pTotLoQ24 pTotHiQ24 b.pmLo16 b.pmHi16 b.lamN b.lamD)
                (fun k => ∑ j ∈ Finset.Ico 0 (m + k), z j) t ≤ (b.h2Val16 : ℝ) / (D16 : ℝ) at hh2
          rw [hsum1] at hh1
          rw [hsum2] at hh2
          linarith

/-- Drop-in TOP-level `δ = 3/4` soundness theorem for `W6Top34BlockHyp` (`jStart = 0` or any `jStart`)! -/
theorem log_bound_of_w8_top34_cert {s b_prev m_split : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (cert : W8BellmanCert)
    (hs : cert.s = s) (hm : cert.m = m_split) (hj : cert.jStart = 0)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hchk : checkW8BellmanCert lnGbCENat160 lnGbCENat160Lo LN_BDRY34_Q24 LN_LOVASZ_Q24
      0 0 ((gsIterUQ24 s b_prev 25).getD m_split 0 : Int)
      ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : Int) cert = true)
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hyp8 : W8Dm2HkzHyp lnGbCENat160 lnGbCENat160Lo cert.s cert.m LN_BDRY34_Q24 LN_LOVASZ_Q24
      0 0 ((gsIterUQ24 s b_prev 25).getD m_split 0 : Int) z := by
    rw [hs, hm]; exact W8Dm2HkzHyp.ofTop34 hyp
  have hmain := checkW8BellmanCert_sound hyp8 (by simpa using hlgsHi) hchk
  rcases hmain with ⟨c, hc, hle⟩
  have hico : Finset.Ico cert.jStart cert.s = Finset.range s := by
    rw [hj, hs]; ext x; simp [Finset.mem_range]
  rw [hico] at hle
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨c, hc, hle.trans hdiv⟩

#print axioms log_theta3_le_psiHatR
#print axioms checkStripQ16_sound
#print axioms checkTransition_sound
#print axioms checkBaseLayer_sound
#print axioms hkz_tail_ineq_gen
#print axioms computeHalfBox_sound
#print axioms checkHalfCertQ16_sound
#print axioms checkW8BellmanCert_sound
#print axioms log_bound_of_w8_top34_cert

end HermiteSVP.W8.BellmanCert
