import Submission.FPDualMathQ
import Submission.GenFPLLL
import Submission.FPSlideDualCut106
import Submission.FPSlideDualCut144
import Submission.BkzMath.CohnElkiesBounds114
import Submission.BkzMath.CohnElkiesBounds144

/-!
# Barrier Domino Induction & Self-Dual `SlideDualProfileCap` Bridge (`FPSlideDualBarrier`)

Pure-math bridge directly on row-major integer bases `R : Fin k → Fin k → ℤ` (zero `Hex.Matrix`
conversion overhead):
1. `PrimalCleanFP` & `DualCleanFP` predicates (`9529/10000` cleanliness directly on `fpProjQForm`
   and `dualVecOfU`), with exact subblock & tail-trim extension lemmas.
2. Exact projected-norm and dual-norm invariance under `PrefixSpanEqB`:
   - `primalCleanFP_of_prefixSpanEqB`: preserved by any basis change with `PrefixSpanEqB a`,
     `PrefixSpanEqB stop`, and `bD' (a + 1) ≤ bD (a + 1)`.
   - `dualCleanFP_of_prefixSpanEqB`: preserved by any basis change with `PrefixSpanEqB a`,
     `PrefixSpanEqB stop`, and `bD' (stop - 1) ≤ bD (stop - 1)`.
3. **Barrier Domino Induction**:
   - `fp_primal_domino_step` & `fp_primal_domino_up`: upward domino proving `PrefixSpanEqB` and
     preserving `PrimalCleanFP` across `SpanOrDropB 9501 10000`.
   - `fp_dual_domino_step` & `fp_dual_domino_down`: downward domino proving `PrefixSpanEqB` and
     preserving `DualCleanFP` across `SpanOrDropB 9501 10000`.
4. **Cohn–Elkies (`d = 1..96`) & `SlideDualProfileCap` Bridges**:
   - `log_primal_of_cleanFP` & `log_dual_of_cleanFP` via `CohnElkiesBounds96.ce_upperTriangular96`.
   - `slideDualProfileCap_of_cleanFP` (Primal `SlideDual`) and
     `slideDualProfileCap_of_cleanFP_dualSlide` (mirror `DualSlide`), feeding `fpCertProvider30`
     and `fpCertProvider60` directly!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Gen.FPSlideDualBarrier

open scoped BigOperators Classical
open HermiteSVP.FP HermiteSVP.Gen
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Bkz HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Gen.FPSlideDualCut106

theorem gsSqQ_congr {k i j : Nat} {R : Fin k → Fin k → ℤ} {hi : i < k} {hj : j < k}
    (h : i = j) : gsSqQ R i hi = gsSqQ R j hj := by subst h; rfl

theorem fpProjQForm_congr_q {k a q₁ q₂ : Nat} {R : Fin k → Fin k → ℤ}
    {h₁ : a + q₁ ≤ k} {h₂ : a + q₂ ≤ k} {z : Nat → ℤ} (hq : q₁ = q₂) :
    fpProjQForm R a q₁ h₁ z = fpProjQForm R a q₂ h₂ z := by subst hq; rfl

theorem dualVecOfU_congr_q {k a q₁ q₂ : Nat} {R : Fin k → Fin k → ℤ}
    {h₁ : a + q₁ ≤ k} {h₂ : a + q₂ ≤ k} {u : Nat → ℝ} (hq : q₁ = q₂) :
    dualVecOfU R a q₁ h₁ u = dualVecOfU R a q₂ h₂ u := by subst hq; rfl

/-! ## Section 1: Elementary `PrefixSpanEqB` & Orthogonal Projection Lemmas -/

/-- `PrefixSpanEqB` implies identical leading Gram determinants `bD (gramMat R') r = bD (gramMat R) r`. -/
theorem bD_eq_of_prefixSpanEqB_fp {k r : Nat} {R0 R : Fin k → Fin k → ℤ}
    (hdet0 : (Matrix.of R0).det ≠ 0) (hr : r ≤ k) (hsp : PrefixSpanEqB R0 R r hr) :
    bD (gramMat R) r = bD (gramMat R0) r := by
  have hM1 : ∀ i : Fin r, ∃ c : Fin r → ℤ, ∀ col : Fin k,
      R ⟨i.val, by omega⟩ col = ∑ t : Fin r, c t * R0 ⟨t.val, by omega⟩ col := fun i => by
    have hmem : memPrefixSpanB R r hr (R ⟨i.val, by omega⟩) :=
      ⟨fun t => if t = i then 1 else 0, fun col => by simp⟩
    exact (hsp (R ⟨i.val, by omega⟩)).mpr hmem
  have hM2 : ∀ i : Fin r, ∃ c : Fin r → ℤ, ∀ col : Fin k,
      R0 ⟨i.val, by omega⟩ col = ∑ t : Fin r, c t * R ⟨t.val, by omega⟩ col := fun i => by
    have hmem : memPrefixSpanB R0 r hr (R0 ⟨i.val, by omega⟩) :=
      ⟨fun t => if t = i then 1 else 0, fun col => by simp⟩
    exact (hsp (R0 ⟨i.val, by omega⟩)).mp hmem
  choose U hU using hM1
  choose V hV using hM2
  let MU : Matrix (Fin r) (Fin r) ℤ := Matrix.of U
  let MV : Matrix (Fin r) (Fin r) ℤ := Matrix.of V
  let G0 : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => gramMat R0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  let G1 : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => gramMat R ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hG1 : G1 = MU * G0 * MU.transpose := by
    ext i j
    simp only [G1, G0, MU, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gramMat]
    have h1 : ∀ col : Fin k, R ⟨i.val, by omega⟩ col * R ⟨j.val, by omega⟩ col =
        ∑ a : Fin r, ∑ b : Fin r, U i a * (R0 ⟨a.val, by omega⟩ col * R0 ⟨b.val, by omega⟩ col) * U j b := fun col => by
      rw [hU i col, hU j col, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    calc ∑ col : Fin k, ∑ a : Fin r, ∑ b : Fin r,
            U i a * (R0 ⟨a.val, by omega⟩ col * R0 ⟨b.val, by omega⟩ col) * U j b
        = ∑ a : Fin r, ∑ col : Fin k, ∑ b : Fin r,
            U i a * (R0 ⟨a.val, by omega⟩ col * R0 ⟨b.val, by omega⟩ col) * U j b := Finset.sum_comm
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ col : Fin k,
            U i a * (R0 ⟨a.val, by omega⟩ col * R0 ⟨b.val, by omega⟩ col) * U j b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b : Fin r, ∑ a : Fin r, ∑ col : Fin k,
            U i a * (R0 ⟨a.val, by omega⟩ col * R0 ⟨b.val, by omega⟩ col) * U j b := Finset.sum_comm
      _ = ∑ b : Fin r, (∑ a : Fin r, U i a * (∑ col : Fin k, R0 ⟨a.val, by omega⟩ col * R0 ⟨b.val, by omega⟩ col)) * U j b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hG0 : G0 = MV * G1 * MV.transpose := by
    ext i j
    simp only [G1, G0, MV, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, gramMat]
    have h1 : ∀ col : Fin k, R0 ⟨i.val, by omega⟩ col * R0 ⟨j.val, by omega⟩ col =
        ∑ a : Fin r, ∑ b : Fin r, V i a * (R ⟨a.val, by omega⟩ col * R ⟨b.val, by omega⟩ col) * V j b := fun col => by
      rw [hV i col, hV j col, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [h1]
    calc ∑ col : Fin k, ∑ a : Fin r, ∑ b : Fin r,
            V i a * (R ⟨a.val, by omega⟩ col * R ⟨b.val, by omega⟩ col) * V j b
        = ∑ a : Fin r, ∑ col : Fin k, ∑ b : Fin r,
            V i a * (R ⟨a.val, by omega⟩ col * R ⟨b.val, by omega⟩ col) * V j b := Finset.sum_comm
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ col : Fin k,
            V i a * (R ⟨a.val, by omega⟩ col * R ⟨b.val, by omega⟩ col) * V j b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b : Fin r, ∑ a : Fin r, ∑ col : Fin k,
            V i a * (R ⟨a.val, by omega⟩ col * R ⟨b.val, by omega⟩ col) * V j b := Finset.sum_comm
      _ = ∑ b : Fin r, (∑ a : Fin r, V i a * (∑ col : Fin k, R ⟨a.val, by omega⟩ col * R ⟨b.val, by omega⟩ col)) * V j b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hd1 : G1.det = MU.det ^ 2 * G0.det := by
    rw [hG1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hd0 : G0.det = MV.det ^ 2 * G1.det := by
    rw [hG0, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hG0_pos : 0 < G0.det := by
    have := bD_gram_pos R0 hdet0 hr; unfold bD at this; rwa [dite_eq_left hr] at this
  have hprod : (MV.det * MU.det) ^ 2 * G0.det = 1 * G0.det := by
    have hEq : G0.det = (MV.det * MU.det) ^ 2 * G0.det := by
      calc G0.det = MV.det ^ 2 * G1.det := hd0
        _ = MV.det ^ 2 * (MU.det ^ 2 * G0.det) := by rw [hd1]
        _ = (MV.det * MU.det) ^ 2 * G0.det := by ring
    linarith
  have hsq1 : (MV.det * MU.det) ^ 2 = 1 := mul_right_cancel₀ hG0_pos.ne' hprod
  have hMU2 : MU.det ^ 2 = 1 := by
    have h1 : MU.det ^ 2 * MV.det ^ 2 = 1 := by linarith [mul_pow MV.det MU.det 2]
    have hnn2 : 0 ≤ MU.det ^ 2 := sq_nonneg _
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · omega
  unfold bD; rw [dite_eq_left hr, dite_eq_left hr]
  change G1.det = G0.det
  rw [hd1, hMU2, one_mul]

/-- Exact Gram–Schmidt expansion of row `i` in `bStar`: `R i = ∑_{l ≤ i} μ_{i,l} b*_l`. -/
theorem row_eq_sum_bStar {k : Nat} (R : Fin k → Fin k → ℤ) (_hdet : (Matrix.of R).det ≠ 0)
    (i : Nat) (hi : i < k) (c : Fin k) :
    (R ⟨i, hi⟩ c : ℚ) =
      bStar R i hi c + ∑ l : Fin i, gsMuQ R i l.val hi (by omega) * bStar R l.val (by omega) c :=
  row_eq_bStar_sum R hi c

/-- `gsMuQ R i i = 1` whenever `R` is nonsingular. -/
theorem gsMuQ_self_fp {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (i : Nat) (hi : i < k) : gsMuQ R i i hi hi = 1 := by
  have hpos : 0 < gsSqQ R i hi := (bStar_props R hdet i hi).2.1
  unfold gsMuQ
  change gsR R i i hi hi / gsSqQ R i hi = 1
  rw [gsR_self R hdet hi, div_self hpos.ne']

/-- Every `bStar R j` (`j < r`) is a rational linear combination of `R 0 .. R j`. -/
theorem bStar_in_span_rows {k : Nat} (R : Fin k → Fin k → ℤ) :
    ∀ (j : Nat) (hj : j < k),
      ∃ coef : Fin (j + 1) → ℚ, ∀ c : Fin k,
        bStar R j hj c = ∑ t : Fin (j + 1), coef t * (R ⟨t.val, by omega⟩ c : ℚ) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hprev : ∀ l : Fin j, ∃ coef : Fin (l.val + 1) → ℚ, ∀ c : Fin k,
        bStar R l.val (by omega) c = ∑ t : Fin (l.val + 1), coef t * (R ⟨t.val, by omega⟩ c : ℚ) :=
      fun l => ih l.val l.isLt (by omega)
    choose C hC using hprev
    refine ⟨fun t =>
      (if t.val = j then 1 else 0) -
        ∑ l : Fin j, gsMuQ R j l.val hj (by omega) *
          (if htl : t.val ≤ l.val then C l ⟨t.val, by omega⟩ else 0), fun c => ?_⟩
    have hdef : bStar R j hj c =
        (R ⟨j, hj⟩ c : ℚ) - ∑ l : Fin j, gsMuQ R j l.val hj (by omega) * bStar R l.val (by omega) c := by
      linarith [row_eq_bStar_sum R hj c]
    rw [hdef]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))]
      · simp
      · intro t _ hne; have : t.val ≠ j := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hC l c, Finset.mul_sum]
      have hsub : (∑ t : Fin (j + 1),
            gsMuQ R j l.val hj (by omega) * (if htl : t.val ≤ l.val then C l ⟨t.val, by omega⟩ else 0) *
              (R ⟨t.val, by omega⟩ c : ℚ)) =
          ∑ t ∈ Finset.univ.filter (fun t : Fin (j + 1) => t.val ≤ l.val),
            gsMuQ R j l.val hj (by omega) * ((if htl : t.val ≤ l.val then C l ⟨t.val, by omega⟩ else 0) * (R ⟨t.val, by omega⟩ c : ℚ)) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun t _ => by ring
        · intro t _ hnot
          have hgt : ¬(t.val ≤ l.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hgt]
      rw [hsub]
      refine Finset.sum_bij (fun u _ => (⟨u.val, by omega⟩ : Fin (j + 1))) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro u1 _ u2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro t ht; exact ⟨⟨t.val, by have := (Finset.mem_filter.mp ht).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro u _; dsimp only; simp only [show u.val ≤ l.val by omega, dite_true, Fin.eta]

/-- If `PrefixSpanEqB R0 R a`, any vector orthogonal to `bStar R0 0..a-1` is orthogonal to `R 0..a-1`
and vice versa (`bStar R0 l ⊥ R j` for `l ≥ a > j`). -/
theorem gsDot_bStar_eq_zero_of_prefixSpan {k a : Nat} {R0 R : Fin k → Fin k → ℤ}
    (hdet0 : (Matrix.of R0).det ≠ 0) (ha : a ≤ k) (hsp : PrefixSpanEqB R0 R a ha)
    {s j : Nat} (hsa : a ≤ s) (hsk : s < k) (hja : j < a) :
    gsDot (bStar R0 s hsk) (fun c => (R ⟨j, by omega⟩ c : ℚ)) = 0 := by
  have hmem : memPrefixSpanB R a ha (R ⟨j, by omega⟩) :=
    ⟨fun t => if t.val = j then 1 else 0, fun c => by
      rw [Finset.sum_eq_single (⟨j, hja⟩ : Fin a)]
      · simp
      · intro t _ hne; have : t.val ≠ j := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
  obtain ⟨coef, hcoef⟩ := (hsp (R ⟨j, by omega⟩)).mpr hmem
  have heq : (fun c => (R ⟨j, by omega⟩ c : ℚ)) =
      fun c => ∑ t : Fin a, (coef t : ℚ) * (R0 ⟨t.val, by omega⟩ c : ℚ) := by
    funext c; rw [hcoef c]; push_cast; rfl
  rw [heq]
  unfold gsDot
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  have hfac : ∑ c : Fin k, bStar R0 s hsk c * ((coef t : ℚ) * (R0 ⟨t.val, by omega⟩ c : ℚ)) =
      (coef t : ℚ) * gsDot (bStar R0 s hsk) (fun c => (R0 ⟨t.val, by omega⟩ c : ℚ)) := by
    unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [hfac]
  have hzero : gsDot (bStar R0 s hsk) (fun c => (R0 ⟨t.val, by omega⟩ c : ℚ)) = 0 := by
    have hdec : (fun c => (R0 ⟨t.val, by omega⟩ c : ℚ)) =
        fun c => bStar R0 t.val (by omega) c +
          ∑ l : Fin t.val, gsMuQ R0 t.val l.val (by omega) (by omega) * bStar R0 l.val (by omega) c := by
      funext c; exact row_eq_sum_bStar R0 hdet0 t.val (by omega) c
    rw [hdec]
    unfold gsDot
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : ∑ c : Fin k, bStar R0 s hsk c * bStar R0 t.val (by omega) c = 0 :=
      (bStar_props R0 hdet0 s hsk).1 t.val (by omega)
    rw [h1, zero_add, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hf : ∑ c : Fin k, bStar R0 s hsk c *
        (gsMuQ R0 t.val l.val (by omega) (by omega) * bStar R0 l.val (by omega) c) =
        gsMuQ R0 t.val l.val (by omega) (by omega) * gsDot (bStar R0 s hsk) (bStar R0 l.val (by omega)) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hf, (bStar_props R0 hdet0 s hsk).1 l.val (by omega), mul_zero]
  rw [hzero, mul_zero]

/-- Orthogonal projection of `v = ∑_{j < a} c_j R_j + ∑_{t < q} x_t R_{a+t}` onto `span(R 0..a-1)^⊥`:
its squared Euclidean norm equals `fpProjQForm R a q haq x`! -/
theorem normSq_proj_eq_fpProjQForm {k a q : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (haq : a + q ≤ k) (x : Nat → ℤ) :
    let v_proj : Fin k → ℚ := fun c =>
      ∑ r ∈ Finset.range q,
        if hr : r < q then
          ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
            bStar R (a + r) (by omega) c
        else 0
    gsDot v_proj v_proj = fpProjQForm R a q haq x ∧
    (∀ j (hj : j < a), gsDot v_proj (fun c => (R ⟨j, by omega⟩ c : ℚ)) = 0) ∧
    (∃ w : Fin a → ℚ, ∀ c : Fin k,
      (∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) =
        v_proj c + ∑ j : Fin a, w j * (R ⟨j.val, by omega⟩ c : ℚ)) := by
  intro v_proj
  let coeff : Nat → ℚ := fun r =>
    if hr : r < q then
      (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0
    else 0
  have hv_eq : ∀ c, v_proj c = ∑ r ∈ Finset.range q,
      if hr : r < q then coeff r * bStar R (a + r) (by omega) c else 0 := fun c => by
    dsimp only [v_proj, coeff]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · -- Norm squared = fpProjQForm
    unfold gsDot fpProjQForm
    simp_rw [hv_eq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp only [hrq, dite_true]
      have hfac : ∑ c : Fin k, coeff r * bStar R (a + r) (by omega) c * (coeff r * bStar R (a + r) (by omega) c) =
          gsSqQ R (a + r) (by omega) * (coeff r) ^ 2 := by
        unfold gsSqQ gsDot; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac]; dsimp only [coeff]; simp only [hrq, dite_true]
    · intro s hs hne
      have hsq := Finset.mem_range.mp hs
      simp only [hrq, hsq, dite_true]
      have hfac : ∑ c : Fin k, coeff r * bStar R (a + r) (by omega) c * (coeff s * bStar R (a + s) (by omega) c) =
          coeff r * coeff s * gsDot (bStar R (a + r) (by omega)) (bStar R (a + s) (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hfac]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [(bStar_props R hdet (a + r) (by omega)).1 (a + s) (by omega), mul_zero]
      · rw [gsDot_comm, (bStar_props R hdet (a + s) (by omega)).1 (a + r) (by omega), mul_zero]
    · intro h; exact absurd hr h
  · -- Orthogonality to R[0..a-1]
    intro j hj
    unfold gsDot
    simp_rw [hv_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrq := Finset.mem_range.mp hr
    simp only [hrq, dite_true]
    have hfac : ∑ c : Fin k, coeff r * bStar R (a + r) (by omega) c * (R ⟨j, by omega⟩ c : ℚ) =
        coeff r * gsDot (bStar R (a + r) (by omega)) (fun c => (R ⟨j, by omega⟩ c : ℚ)) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hfac, gsDot_bStar_eq_zero_of_prefixSpan hdet (by omega) (PrefixSpanEqB.refl R a (by omega))
        (by omega) (by omega) hj, mul_zero]
  · -- Difference lies in span_ℚ(R 0..a-1)
    have hpref : ∀ l : Fin a, ∃ coef : Fin (l.val + 1) → ℚ, ∀ c : Fin k,
        bStar R l.val (by omega) c = ∑ u : Fin (l.val + 1), coef u * (R ⟨u.val, by omega⟩ c : ℚ) :=
      fun l => bStar_in_span_rows R l.val (by omega)
    choose C hC using hpref
    let bCoeff : Fin a → ℚ := fun l =>
      ∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) else 0
    refine ⟨fun j => ∑ l : Fin a, bCoeff l * (if hjl : j.val ≤ l.val then C l ⟨j.val, by omega⟩ else 0), fun c => ?_⟩
    have hsum_rows : (∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) =
        v_proj c + ∑ l : Fin a, bCoeff l * bStar R l.val (by omega) c := by
      have hexp : ∀ t ∈ Finset.range q,
          (if ht : t < q then (x t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) =
          (if ht : t < q then (x t : ℚ) * bStar R (a + t) (by omega) c +
            ∑ r ∈ Finset.range t, (if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) +
            ∑ l : Fin a, (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c
           else 0) := fun t ht => by
        have htq := Finset.mem_range.mp ht
        simp only [htq, dite_true]
        rw [row_eq_sum_bStar R hdet (a + t) (by omega) c, mul_add, Finset.mul_sum]
        have hsplit : (∑ l : Fin (a + t), (x t : ℚ) * (gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c)) =
            (∑ l : Fin a, (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
            (∑ r ∈ Finset.range t, if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) := by
          have h1 : (∑ l : Fin (a + t), (x t : ℚ) * (gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c)) =
              ∑ l ∈ Finset.range (a + t), if hl : l < a + t then (x t : ℚ) * gsMuQ R (a + t) l (by omega) (by omega) * bStar R l (by omega) c else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun l _ => by simp only [l.isLt, dite_true]; ring
          rw [h1, Finset.sum_range_add]
          congr 1
          · rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun l _ => by simp only [show l.val < a + t by omega, dite_true]
          · exact Finset.sum_congr rfl fun r hr => by
              have hrt := Finset.mem_range.mp hr
              simp only [hrt, show a + r < a + t by omega, dite_true]
        rw [hsplit]; ring
      rw [Finset.sum_congr rfl hexp]
      have hsplit3 : (∑ t ∈ Finset.range q,
            if ht : t < q then
              (x t : ℚ) * bStar R (a + t) (by omega) c +
              (∑ r ∈ Finset.range t, if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) +
              (∑ l : Fin a, (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c)
            else 0) =
          (∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * bStar R (a + t) (by omega) c else 0) +
          (∑ t ∈ Finset.range q, if ht : t < q then ∑ r ∈ Finset.range t, if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0 else 0) +
          (∑ t ∈ Finset.range q, if ht : t < q then ∑ l : Fin a, (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t ht => by simp only [Finset.mem_range.mp ht, dite_true]
      rw [hsplit3]
      have hpart3 : (∑ t ∈ Finset.range q, if ht : t < q then ∑ l : Fin a, (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0) =
          ∑ l : Fin a, bCoeff l * bStar R l.val (by omega) c := by
        have h1 : (∑ t ∈ Finset.range q, if ht : t < q then ∑ l : Fin a, (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0) =
            ∑ t ∈ Finset.range q, ∑ l : Fin a, if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0 :=
          Finset.sum_congr rfl fun t ht => by simp only [Finset.mem_range.mp ht, dite_true]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [bCoeff]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t ht => by simp only [Finset.mem_range.mp ht, dite_true]
      have hpart12 :
          (∑ t ∈ Finset.range q, if ht : t < q then (x t : ℚ) * bStar R (a + t) (by omega) c else 0) +
          (∑ t ∈ Finset.range q, if ht : t < q then ∑ r ∈ Finset.range t, if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0 else 0) =
          v_proj c := by
        have htri : (∑ t ∈ Finset.range q, if ht : t < q then ∑ r ∈ Finset.range t, if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0 else 0) =
            ∑ r ∈ Finset.range q, if hr : r < q then
              (∑ t ∈ Finset.Ico (r + 1) q, if ht : t < q then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) * bStar R (a + r) (by omega) c
            else 0 := by
          have hA : (∑ t ∈ Finset.range q, if ht : t < q then ∑ r ∈ Finset.range t, if hr : r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0 else 0) =
              ∑ t ∈ Finset.range q, ∑ r ∈ Finset.range q,
                if h : t < q ∧ r < t then (x t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            have htq := Finset.mem_range.mp ht
            simp only [htq, dite_true]
            rw [← Finset.sum_subset (Finset.range_mono htq.le)]
            · exact Finset.sum_congr rfl fun r hr => by simp only [htq, Finset.mem_range.mp hr, and_self, dite_true]
            · intro r _ hnot; simp only [Finset.mem_range] at hnot; simp [hnot]
          rw [hA, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrq := Finset.mem_range.mp hr
          simp only [hrq, dite_true, Finset.sum_mul]
          rw [← Finset.sum_subset (s₁ := Finset.Ico (r + 1) q) (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)]
          · exact Finset.sum_congr rfl fun t ht => by
              have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
              simp only [h2, show r < t by omega, and_self, dite_true]
          · intro t ht hnot
            have htq := Finset.mem_range.mp ht
            have hle : ¬(r < t) := fun hlt => hnot (Finset.mem_Ico.mpr ⟨by omega, htq⟩)
            simp [hle]
        rw [htri, ← Finset.sum_add_distrib]
        dsimp only [v_proj]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrq := Finset.mem_range.mp hr
        simp only [hrq, dite_true]; ring
      rw [hpart3, hpart12]
    rw [hsum_rows]; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hC l c, Finset.mul_sum]
    have hsub : (∑ j : Fin a,
          bCoeff l * (if hjl : j.val ≤ l.val then C l ⟨j.val, by omega⟩ else 0) * (R ⟨j.val, by omega⟩ c : ℚ)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val ≤ l.val),
          bCoeff l * ((if hjl : j.val ≤ l.val then C l ⟨j.val, by omega⟩ else 0) * (R ⟨j.val, by omega⟩ c : ℚ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun j _ => by ring
      · intro j _ hnot
        have hgt : ¬(j.val ≤ l.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hgt]
    rw [hsub]
    refine Finset.sum_bij (fun u _ => (⟨u.val, by omega⟩ : Fin a)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro u1 _ u2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj; exact ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro u _; dsimp only; simp only [show u.val ≤ l.val by omega, dite_true, Fin.eta]

/-- Uniqueness of orthogonal projection onto `span(R 0..a-1)^⊥`: if `v1 - v2 ∈ span_ℚ(R 0..a-1)`
and both `v1, v2 ⊥ R 0..a-1`, then `v1 = v2`! -/
theorem eq_of_orth_and_diff_in_span {k a : Nat} {R : Fin k → Fin k → ℤ}
    (ha : a ≤ k) {v1 v2 : Fin k → ℚ}
    (h1 : ∀ j (hj : j < a), gsDot v1 (fun c => (R ⟨j, by omega⟩ c : ℚ)) = 0)
    (h2 : ∀ j (hj : j < a), gsDot v2 (fun c => (R ⟨j, by omega⟩ c : ℚ)) = 0)
    (hdiff : ∃ w : Fin a → ℚ, ∀ c : Fin k, v1 c - v2 c = ∑ j : Fin a, w j * (R ⟨j.val, by omega⟩ c : ℚ)) :
    v1 = v2 := by
  obtain ⟨w, hw⟩ := hdiff
  have hnorm0 : gsDot (fun c => v1 c - v2 c) (fun c => v1 c - v2 c) = 0 := by
    have h_orth : ∀ j : Fin a, gsDot (fun c => v1 c - v2 c) (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) = 0 := fun j => by
      unfold gsDot
      have : ∑ c : Fin k, (v1 c - v2 c) * (R ⟨j.val, by omega⟩ c : ℚ) =
          gsDot v1 (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) -
          gsDot v2 (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) := by
        unfold gsDot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [this, h1 j.val j.isLt, h2 j.val j.isLt, sub_self]
    unfold gsDot
    have : ∑ c : Fin k, (v1 c - v2 c) * (v1 c - v2 c) =
        ∑ j : Fin a, w j * gsDot (fun c => v1 c - v2 c) (fun c => (R ⟨j.val, by omega⟩ c : ℚ)) := by
      simp_rw [hw, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [this]; exact Finset.sum_eq_zero fun j _ => by rw [h_orth j, mul_zero]
  funext c
  have hsq0 : (v1 c - v2 c) ^ 2 = 0 := by
    have hle : (v1 c - v2 c) ^ 2 ≤ gsDot (fun c => v1 c - v2 c) (fun c => v1 c - v2 c) := by
      unfold gsDot
      have := Finset.single_le_sum (f := fun i : Fin k => (v1 i - v2 i) * (v1 i - v2 i))
        (fun i _ => mul_self_nonneg _) (Finset.mem_univ c)
      linarith [sq (v1 c - v2 c)]
    linarith [sq_nonneg (v1 c - v2 c)]
  have h0 : v1 c - v2 c = 0 := sq_eq_zero_iff.mp hsq0
  linarith

/-- Linear independence of the first `r` rows of a nonsingular basis `R`. -/
theorem rows_linear_indep {k r : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (hr : r ≤ k) (c : Fin r → ℚ)
    (h0 : ∀ col : Fin k, ∑ t : Fin r, c t * (R ⟨t.val, by omega⟩ col : ℚ) = 0) :
    ∀ t : Fin r, c t = 0 := by
  let cFull : Fin k → ℚ := fun i => if hi : i.val < r then c ⟨i.val, hi⟩ else 0
  have hfull : Matrix.vecMul cFull ((Matrix.of R).map (Int.cast : ℤ → ℚ)) = 0 := by
    funext col
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply, cFull]
    have hsub : (∑ i : Fin k, (if hi : i.val < r then c ⟨i.val, hi⟩ else 0) * (R i col : ℚ)) =
        ∑ t : Fin r, c t * (R ⟨t.val, by omega⟩ col : ℚ) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin k => i.val < r)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i1 _ i2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro t _; exact ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩
        · intro i hi; simp only [(Finset.mem_filter.mp hi).2, dite_true]
      · intro i _ hnot
        have hge : ¬(i.val < r) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hge]
    rw [hsub, h0 col]
  have hdetQ : ((Matrix.of R).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.mpr hdet
  have hc0 : cFull = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdetQ hfull
  intro t
  have := congrFun hc0 ⟨t.val, by omega⟩
  simpa [cFull, t.isLt] using this

/-! ## Section 2: `PrimalCleanFP`, `DualCleanFP`, Subblocks, Tail-Trim & `PrefixSpanEqB` Invariance -/

/-- `(num/den)`-Primal-SVP cleanliness directly on row-major basis `R` over block `[a, stop)`. -/
def PrimalCleanFP (num den : Nat) {k : Nat} (R : Fin k → Fin k → ℤ) (a stop : Nat) : Prop :=
  ∀ (ha : a < stop) (hstop : stop ≤ k) (z : Nat → ℤ),
    (∃ t < stop - a, z t ≠ 0) →
    (num : ℚ) * gsSqQ R a (by omega) ≤ (den : ℚ) * fpProjQForm R a (stop - a) (by omega) z

/-- `(num/den)`-Dual-SVP cleanliness directly on row-major basis `R` over block `[a, stop)`. -/
def DualCleanFP (num den : Nat) {k : Nat} (R : Fin k → Fin k → ℤ) (a stop : Nat) : Prop :=
  ∀ (ha : a < stop) (hstop : stop ≤ k) (u : Nat → ℤ),
    (∃ t < stop - a, u t ≠ 0) →
    (num : ℝ) ≤ (den : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) *
      (∑ c : Fin k, dualVecOfU R a (stop - a) (by omega)
        (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2)

theorem primalCleanFP_mono {num₁ num₂ den : Nat} {k a stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : num₁ ≤ num₂)
    (h : PrimalCleanFP num₂ den R a stop) : PrimalCleanFP num₁ den R a stop := by
  intro ha hstop z hnz
  have h1 := h ha hstop z hnz
  have hpos : 0 ≤ gsSqQ R a (by omega) := (bStar_props R hdet a (by omega)).2.1.le
  have hleQ : (num₁ : ℚ) ≤ (num₂ : ℚ) := by exact_mod_cast hle
  nlinarith

theorem dualCleanFP_mono {num₁ num₂ den : Nat} {k a stop : Nat} {R : Fin k → Fin k → ℤ}
    (hle : num₁ ≤ num₂) (h : DualCleanFP num₂ den R a stop) : DualCleanFP num₁ den R a stop := by
  intro ha hstop u hnz
  have h1 := h ha hstop u hnz
  have hleR : (num₁ : ℝ) ≤ (num₂ : ℝ) := by exact_mod_cast hle
  linarith

/-- Subblock restriction of `PrimalCleanFP`: `[a, stop)` clean implies `[a, stop')` clean (`a < stop' ≤ stop`). -/
theorem primalCleanFP_subblock {num den k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hstop : stop ≤ k) (hle : stop' ≤ stop) (h : PrimalCleanFP num den R a stop) :
    PrimalCleanFP num den R a stop' := by
  intro ha _ z hnz
  let z' : Nat → ℤ := fun t => if t < stop' - a then z t else 0
  have hnz' : ∃ t < stop - a, z' t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz; exact ⟨t, by omega, by simp [z', ht, htnz]⟩
  have hbig := h (by omega) hstop z' hnz'
  have hEq : fpProjQForm R a (stop - a) (by omega) z' = fpProjQForm R a (stop' - a) (by omega) z := by
    unfold fpProjQForm
    rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      simp only [hr', show r < stop - a by omega, dite_true, z', ↓reduceIte]
      have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then ((if t < stop' - a then z t else 0 : ℤ) : ℚ) *
              gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
          ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
            if ht : t < stop' - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have ht2 := (Finset.mem_Ico.mp ht).2
          simp only [ht2, show t < stop - a by omega, dite_true, ↓reduceIte]
        · intro t ht hnot
          have ht1 := (Finset.mem_Ico.mp ht).1
          have ht2 := (Finset.mem_Ico.mp ht).2
          have hge : ¬(t < stop' - a) := fun h => hnot (Finset.mem_Ico.mpr ⟨ht1, h⟩)
          simp [ht2, hge]
      rw [hsub]
    · intro r hr hnot
      have hr2 := Finset.mem_range.mp hr
      have hge : ¬(r < stop' - a) := fun h => hnot (Finset.mem_range.mpr h)
      simp only [hr2, dite_true, z', hge, ↓reduceIte, Int.cast_zero, zero_add]
      have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
          if ht : t < stop - a then ((if t < stop' - a then z t else 0 : ℤ) : ℚ) *
            gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          simp [ht2, show ¬(t < stop' - a) by omega]
      rw [hsum0]; ring
  rwa [hEq] at hbig

/-- Helper: `fwdSub` shifts cleanly under zero left-padding. -/
theorem fwdSub_zero_pad (L : Nat → Nat → ℝ) (u : Nat → ℝ) (shift : Nat) :
    (∀ r < shift, fwdSub L (fun t => if t < shift then 0 else u (t - shift)) r = 0) ∧
    (∀ t, fwdSub L (fun r => if r < shift then 0 else u (r - shift)) (shift + t) =
      fwdSub (fun i j => L (shift + i) (shift + j)) u t) := by
  let uPad : Nat → ℝ := fun t => if t < shift then 0 else u (t - shift)
  have hlo : ∀ r < shift, fwdSub L uPad r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [fwdSub]; simp only [uPad, hr, ↓reduceIte, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := Finset.mem_range.mp j.2
      rw [ih j.1 hj (by omega), mul_zero]
  refine ⟨hlo, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [fwdSub, fwdSub]
    simp only [uPad, show ¬(shift + t < shift) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    congr 1
    rw [Finset.sum_attach (Finset.range (shift + t)) (fun j => L (shift + t) j * fwdSub L uPad j),
        Finset.sum_attach (Finset.range t) (fun j => L (shift + t) (shift + j) *
          fwdSub (fun i j => L (shift + i) (shift + j)) u j),
        Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range shift, L (shift + t) x * fwdSub L uPad x = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hlo x (Finset.mem_range.mp hx), mul_zero]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj)]

/-- Subblock restriction of `DualCleanFP`: `[a, stop)` clean implies `[a', stop)` clean (`a ≤ a' < stop`). -/
theorem dualCleanFP_subblock {num den k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (h : DualCleanFP num den R a stop) :
    DualCleanFP num den R a' stop := by
  intro ha' hstop u hnz
  let shift := a' - a
  let uBig : Nat → ℤ := fun t => if t < shift then 0 else u (t - shift)
  have hnz' : ∃ t < stop - a, uBig t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨shift + t, by dsimp [shift]; omega, by
      simp only [uBig, show ¬(shift + t < shift) by omega, ↓reduceIte, Nat.add_sub_cancel_left]; exact htnz⟩
  have hbig := h (by omega) hstop uBig hnz'
  rw [dualVecOfU_normSq (by omega) hdet] at hbig
  rw [dualVecOfU_normSq (by omega) hdet]
  let Lbig : Nat → Nat → ℝ := fun i j =>
    if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lsm : Nat → Nat → ℝ := fun i j =>
    if h : i < stop - a' ∧ j < stop - a' then (gsMuQ R (a' + i) (a' + j) (by omega) (by omega) : ℝ) else 0
  let uSmR : Nat → ℝ := fun r => if r < stop - a' then (u r : ℝ) else 0
  let uBigR : Nat → ℝ := fun r => if r < stop - a then (uBig r : ℝ) else 0
  have huEq : uBigR = fun t => if t < shift then 0 else uSmR (t - shift) := by
    funext t; dsimp only [uBigR, uSmR, uBig, shift]
    by_cases h1 : t < a' - a
    · simp [h1]
    · by_cases h2 : t < stop - a
      · simp [h1, h2, show t - (a' - a) < stop - a' by omega]
      · simp [h1, h2, show ¬(t - (a' - a) < stop - a') by omega]
  have hpad := fwdSub_zero_pad Lbig uSmR shift
  have hL_eq : ∀ t < stop - a', fwdSub (fun i j => Lbig (shift + i) (shift + j)) uSmR t = fwdSub Lsm uSmR t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rw [fwdSub, fwdSub]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjt := Finset.mem_range.mp j.2
      rw [ih j.1 hjt (by omega)]
      dsimp only [Lbig, Lsm, shift]
      simp only [show a' - a + j.1 < stop - a by omega, show a' - a + t < stop - a by omega,
        ht, show j.1 < stop - a' by omega, and_self, dite_true,
        show a + (a' - a + t) = a' + t by omega, show a + (a' - a + j.1) = a' + j.1 by omega]
  have hsum_eq : (∑ s ∈ Finset.range (stop - a), fwdSub Lbig uBigR s ^ 2 / gsSq (rowToCol R) (a + s)) =
      ∑ s ∈ Finset.range (stop - a'), fwdSub Lsm uSmR s ^ 2 / gsSq (rowToCol R) (a' + s) := by
    rw [huEq, show stop - a = shift + (stop - a') by dsimp [shift]; omega, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range shift,
        fwdSub Lbig (fun t => if t < shift then 0 else uSmR (t - shift)) x ^ 2 / gsSq (rowToCol R) (a + x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hpad.1 x (Finset.mem_range.mp hx)]; ring
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [hpad.2 s, hL_eq s hs', show a + (shift + s) = a' + s by dsimp [shift]; omega]
  rwa [hsum_eq] at hbig

/-- **Primal Tail-Trim Extension**: if `[a, stop')` is `PrimalCleanFP num den` and every trimmed
index `j ∈ [stop', stop)` satisfies `num * gsSqQ R a ≤ den * gsSqQ R j`, then `[a, stop)` is `PrimalCleanFP num den`! -/
theorem primalCleanFP_extend_of_trim {num den k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (ha' : a < stop') (hle : stop' ≤ stop)
    (hclean : PrimalCleanFP num den R a stop')
    (htrim : ∀ j (hj1 : stop' ≤ j) (hj2 : j < stop) (hjk : j < k),
      (num : ℚ) * gsSqQ R a (by omega) ≤ (den : ℚ) * gsSqQ R j hjk) :
    PrimalCleanFP num den R a stop := by
  intro ha hstop z hnz
  by_cases htail : ∃ t, stop' - a ≤ t ∧ t < stop - a ∧ z t ≠ 0
  · -- Largest nonzero coordinate m ∈ [stop' - a, stop - a)
    let S := (Finset.range (stop - a)).filter (fun t => z t ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨t, _, ht2, htnz⟩ := htail
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, htnz⟩⟩
    let m := S.max' hSne
    have hm_mem := S.max'_mem hSne
    have hm_lt : m < stop - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_nz : z m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hm_ge : stop' - a ≤ m := by
      obtain ⟨t, ht1, ht2, htnz⟩ := htail
      exact le_trans ht1 (S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, htnz⟩))
    have hgt_zero : ∀ t, m < t → t < stop - a → z t = 0 := fun t ht1 ht2 => by
      by_contra hnz_t
      have hle_m := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hnz_t⟩)
      omega
    have hterm_le : gsSqQ R (a + m) (by omega) ≤ fpProjQForm R a (stop - a) (by omega) z := by
      unfold fpProjQForm
      have h1 := Finset.single_le_sum (f := fun r =>
          if hr : r < stop - a then
            gsSqQ R (a + r) (by omega) *
              ((z r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) (stop - a),
                if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0)
        (fun r _ => by
          split_ifs with hr
          · exact mul_nonneg (bStar_props R hdet (a + r) (by omega)).2.1.le (sq_nonneg _)
          · exact le_rfl)
        (Finset.mem_range.mpr hm_lt)
      simp only [hm_lt, dite_true] at h1
      have hsum0 : (∑ t ∈ Finset.Ico (m + 1) (stop - a),
          if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + m) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          simp [ht2, hgt_zero t (by omega) ht2]
      rw [hsum0, add_zero] at h1
      have hzm1 : (1 : ℚ) ≤ (z m : ℚ) ^ 2 := by
        have hI : (1 : ℤ) ≤ z m * z m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
        have hQ : (1 : ℚ) ≤ (z m : ℚ) * (z m : ℚ) := by exact_mod_cast hI
        linarith [sq (z m : ℚ)]
      have hpos := (bStar_props R hdet (a + m) (by omega)).2.1.le
      nlinarith
    have htr := htrim (a + m) (by omega) (by omega) (by omega)
    nlinarith [show (0 : ℚ) ≤ (den : ℚ) from Nat.cast_nonneg _]
  · push Not at htail
    have hnz' : ∃ t < stop' - a, z t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      by_cases hlt : t < stop' - a
      · exact ⟨t, hlt, htnz⟩
      · exact absurd (htail t (by omega) ht) htnz
    have hcl := hclean ha' (by omega) z hnz'
    have hEq : fpProjQForm R a (stop - a) (by omega) z = fpProjQForm R a (stop' - a) (by omega) z := by
      unfold fpProjQForm
      rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        simp only [hr', show r < stop - a by omega, dite_true]
        have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
              if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
            ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
              if ht : t < stop' - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
          rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
          · refine Finset.sum_congr rfl fun t ht => ?_
            have ht2 := (Finset.mem_Ico.mp ht).2
            simp only [ht2, show t < stop - a by omega, dite_true]
          · intro t ht hnot
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            have hge : stop' - a ≤ t := by by_contra hlt; exact hnot (Finset.mem_Ico.mpr ⟨ht1, by omega⟩)
            simp [ht2, htail t hge ht2]
        rw [hsub]
      · intro r hr hnot
        have hr2 := Finset.mem_range.mp hr
        have hge : stop' - a ≤ r := by by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
        simp only [hr2, dite_true, htail r hge hr2, Int.cast_zero, zero_add]
        have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
            simp [ht2, htail t (by omega) ht2]
        rw [hsum0]; ring
    rwa [hEq]

/-- **Dual Tail-Trim Extension**: if `[a', stop)` is `DualCleanFP num den` and every trimmed
index `j ∈ [a, a')` satisfies `num * gsSqQ R j ≤ den * gsSqQ R (stop - 1)`, then `[a, stop)` is `DualCleanFP num den`! -/
theorem dualCleanFP_extend_of_trim {num den k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (ha' : a' < stop)
    (hclean : DualCleanFP num den R a' stop)
    (htrim : ∀ j (hj1 : a ≤ j) (hj2 : j < a') (hjk : j < k) (hsl : stop - 1 < k),
      (num : ℝ) * (gsSqQ R j hjk : ℝ) ≤ (den : ℝ) * (gsSqQ R (stop - 1) hsl : ℝ)) :
    DualCleanFP num den R a stop := by
  intro ha hstop u hnz
  by_cases hhead : ∃ t < a' - a, u t ≠ 0
  · -- Smallest nonzero coordinate m < a' - a
    let S := (Finset.range (a' - a)).filter (fun t => u t ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨t, ht, htnz⟩ := hhead
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, htnz⟩⟩
    let m := S.min' hSne
    have hm_mem := S.min'_mem hSne
    have hm_lt : m < a' - a := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_nz : u m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hlt_zero : ∀ t < m, u t = 0 := fun t ht => by
      by_contra hnz_t
      have hle_m := S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnz_t⟩)
      omega
    rw [dualVecOfU_normSq (by omega) hdet]
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let uR : Nat → ℝ := fun r => if r < stop - a then (u r : ℝ) else 0
    have hfw0 : ∀ t < m, fwdSub L uR t = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        rw [fwdSub]
        have hu0 : uR t = 0 := by simp [uR, hlt_zero t ht]
        rw [hu0, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun j _ => by
          have hj := Finset.mem_range.mp j.2
          rw [ih j.1 hj (by omega), mul_zero]
    have hfwm : fwdSub L uR m = (u m : ℝ) := by
      rw [fwdSub]
      have hu : uR m = (u m : ℝ) := by simp [uR, show m < stop - a by omega]
      rw [hu, sub_eq_self]
      refine Finset.sum_eq_zero fun j _ => by rw [hfw0 j.1 (Finset.mem_range.mp j.2), mul_zero]
    have hterm_le : (1 : ℝ) / (gsSqQ R (a + m) (by omega) : ℝ) ≤
        ∑ s ∈ Finset.range (stop - a), fwdSub L uR s ^ 2 / gsSq (rowToCol R) (a + s) := by
      have h1 := Finset.single_le_sum (f := fun s => fwdSub L uR s ^ 2 / gsSq (rowToCol R) (a + s))
        (fun s hs => by
          have hs' := Finset.mem_range.mp hs
          rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
          exact div_nonneg (sq_nonneg _) (by exact_mod_cast (bStar_props R hdet (a + s) (by omega)).2.1.le))
        (Finset.mem_range.mpr (by omega : m < stop - a))
      rw [hfwm, gsSq_rowToCol_eq_gsSqQ R hdet (by omega)] at h1
      have hum1 : (1 : ℝ) ≤ (u m : ℝ) ^ 2 := by
        have hI : (1 : ℤ) ≤ u m * u m := by rcases lt_or_gt_of_ne hm_nz with h | h <;> nlinarith
        have hR : (1 : ℝ) ≤ (u m : ℝ) * (u m : ℝ) := by exact_mod_cast hI
        linarith [sq (u m : ℝ)]
      have hpos : (0 : ℝ) < (gsSqQ R (a + m) (by omega) : ℝ) := by
        exact_mod_cast (bStar_props R hdet (a + m) (by omega)).2.1
      exact (div_le_div_of_nonneg_right hum1 hpos.le).trans h1
    have htr := htrim (a + m) (by omega) (by omega) (by omega) (by omega)
    have hpos_m : (0 : ℝ) < (gsSqQ R (a + m) (by omega) : ℝ) := by
      exact_mod_cast (bStar_props R hdet (a + m) (by omega)).2.1
    have hpos_last : (0 : ℝ) < (gsSqQ R (stop - 1) (by omega) : ℝ) := by
      exact_mod_cast (bStar_props R hdet (stop - 1) (by omega)).2.1
    have hmul1 : (den : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) * ((1 : ℝ) / (gsSqQ R (a + m) (by omega) : ℝ)) ≤
        (den : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) *
          ∑ s ∈ Finset.range (stop - a), fwdSub L uR s ^ 2 / gsSq (rowToCol R) (a + s) :=
      mul_le_mul_of_nonneg_left hterm_le (mul_nonneg (Nat.cast_nonneg _) hpos_last.le)
    have hnum_le : (num : ℝ) ≤ (den : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) * ((1 : ℝ) / (gsSqQ R (a + m) (by omega) : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hpos_m]; exact htr
    exact hnum_le.trans hmul1
  · push Not at hhead
    let shift := a' - a
    let uSub : Nat → ℤ := fun t => u (shift + t)
    have hnz' : ∃ t < stop - a', uSub t ≠ 0 := by
      obtain ⟨t, ht, htnz⟩ := hnz
      have hge : shift ≤ t := by by_contra hlt; exact htnz (hhead t (by dsimp [shift] at hlt; omega))
      exact ⟨t - shift, by dsimp [shift] at hge ⊢; omega, by
        simp only [uSub, show shift + (t - shift) = t by omega]; exact htnz⟩
    have hcl := hclean ha' hstop uSub hnz'
    rw [dualVecOfU_normSq (by omega) hdet] at hcl
    rw [dualVecOfU_normSq (by omega) hdet]
    let Lbig : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let Lsm : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a' ∧ j < stop - a' then (gsMuQ R (a' + i) (a' + j) (by omega) (by omega) : ℝ) else 0
    let uSmR : Nat → ℝ := fun r => if r < stop - a' then (uSub r : ℝ) else 0
    let uBigR : Nat → ℝ := fun r => if r < stop - a then (u r : ℝ) else 0
    have huEq : uBigR = fun t => if t < shift then 0 else uSmR (t - shift) := by
      funext t; dsimp only [uBigR, uSmR, uSub, shift]
      by_cases h1 : t < a' - a
      · simp [h1, hhead t h1]
      · by_cases h2 : t < stop - a
        · simp [h1, h2, show t - (a' - a) < stop - a' by omega, show a' - a + (t - (a' - a)) = t by omega]
        · simp [h1, h2, show ¬(t - (a' - a) < stop - a') by omega]
    have hpad := fwdSub_zero_pad Lbig uSmR shift
    have hL_eq : ∀ t < stop - a', fwdSub (fun i j => Lbig (shift + i) (shift + j)) uSmR t = fwdSub Lsm uSmR t := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        rw [fwdSub, fwdSub]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjt := Finset.mem_range.mp j.2
        rw [ih j.1 hjt (by omega)]
        dsimp only [Lbig, Lsm, shift]
        simp only [show a' - a + j.1 < stop - a by omega, show a' - a + t < stop - a by omega,
          ht, show j.1 < stop - a' by omega, and_self, dite_true,
          show a + (a' - a + t) = a' + t by omega, show a + (a' - a + j.1) = a' + j.1 by omega]
    have hsum_eq : (∑ s ∈ Finset.range (stop - a), fwdSub Lbig uBigR s ^ 2 / gsSq (rowToCol R) (a + s)) =
        ∑ s ∈ Finset.range (stop - a'), fwdSub Lsm uSmR s ^ 2 / gsSq (rowToCol R) (a' + s) := by
      rw [huEq, show stop - a = shift + (stop - a') by dsimp [shift]; omega, Finset.sum_range_add]
      have hz : ∑ x ∈ Finset.range shift,
          fwdSub Lbig (fun t => if t < shift then 0 else uSmR (t - shift)) x ^ 2 / gsSq (rowToCol R) (a + x) = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hpad.1 x (Finset.mem_range.mp hx)]; ring
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.mp hs
      rw [hpad.2 s, hL_eq s hs', show a + (shift + s) = a' + s by dsimp [shift]; omega]
    rwa [hsum_eq]

/-- Key projection transport: under `PrefixSpanEqB R R' a` and `PrefixSpanEqB R R' stop`, every
nonzero block vector `z'` in `R'` has a nonzero block vector `z` in `R` with the EXACT SAME
projected squared norm (`fpProjQForm R a (stop-a) z = fpProjQForm R' a (stop-a) z'`)! -/
theorem exists_eq_fpProjQForm_of_prefixSpanEqB {k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega)) (hspS : PrefixSpanEqB R R' stop hstop)
    (z' : Nat → ℤ) (hnz' : ∃ t < stop - a, z' t ≠ 0) :
    ∃ z : Nat → ℤ, (∃ t < stop - a, z t ≠ 0) ∧
      fpProjQForm R a (stop - a) (by omega) z = fpProjQForm R' a (stop - a) (by omega) z' := by
  let v : Fin k → ℤ := fun c => ∑ t ∈ Finset.range (stop - a), z' t * (if ht : t < stop - a then R' ⟨a + t, by omega⟩ c else 0)
  have hv_mem : memPrefixSpanB R' stop hstop v := by
    refine ⟨fun i => if a ≤ i.val then z' (i.val - a) else 0, fun c => ?_⟩
    dsimp only [v]
    have h1 : (∑ i : Fin stop, (if a ≤ i.val then z' (i.val - a) else 0) * R' ⟨i.val, by omega⟩ c) =
        ∑ i ∈ Finset.range stop, if hi : i < stop then (if a ≤ i then z' (i - a) else 0) * R' ⟨i, by omega⟩ c else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, dite_true]
    have hsplit : ∀ f : Nat → ℤ, ∑ i ∈ Finset.range stop, f i =
        (∑ i ∈ Finset.range a, f i) + (∑ t ∈ Finset.range (stop - a), f (a + t)) := fun f => by
      conv_lhs => rw [show stop = a + (stop - a) by omega]
      exact Finset.sum_range_add f a (stop - a)
    rw [h1, hsplit]
    have hz : ∑ i ∈ Finset.range a,
        (if hi : i < stop then (if a ≤ i then z' (i - a) else 0) * R' ⟨i, by omega⟩ c else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hia := Finset.mem_range.mp hi; simp [show ¬(a ≤ i) by omega]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htq := Finset.mem_range.mp ht
    simp only [htq, show a + t < stop by omega, show a ≤ a + t by omega, dite_true, ↓reduceIte,
      Nat.add_sub_cancel_left]
  obtain ⟨cR, hcR⟩ := (hspS v).mpr hv_mem
  let z : Nat → ℤ := fun t => if ht : t < stop - a then cR ⟨a + t, by omega⟩ else 0
  have hnz : ∃ t < stop - a, z t ≠ 0 := by
    by_contra h0; push Not at h0
    have hv_pref : memPrefixSpanB R a (by omega) v := by
      refine ⟨fun j => cR ⟨j.val, by omega⟩, fun c => ?_⟩
      rw [hcR c]
      have h1 : (∑ i : Fin stop, cR i * R ⟨i.val, by omega⟩ c) =
          ∑ i ∈ Finset.range stop, if hi : i < stop then cR ⟨i, hi⟩ * R ⟨i, by omega⟩ c else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, dite_true]
      have hsplit : ∀ f : Nat → ℤ, ∑ i ∈ Finset.range stop, f i =
          (∑ i ∈ Finset.range a, f i) + (∑ t ∈ Finset.range (stop - a), f (a + t)) := fun f => by
        conv_lhs => rw [show stop = a + (stop - a) by omega]
        exact Finset.sum_range_add f a (stop - a)
      rw [h1, hsplit]
      have htail0 : ∑ t ∈ Finset.range (stop - a),
          (if hi : a + t < stop then cR ⟨a + t, hi⟩ * R ⟨a + t, by omega⟩ c else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have htq := Finset.mem_range.mp ht
          have hzt := h0 t htq
          simp only [z, htq, dite_true] at hzt
          simp [show a + t < stop by omega, hzt]
      rw [htail0, add_zero, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp only [show j.val < stop by omega, dite_true]
    obtain ⟨d', hd'⟩ := (hspA v).mp hv_pref
    -- Now ∑_{t<stop-a} z' t R'[a+t] - ∑_{j<a} d' j R'[j] = 0 -> contradicts linear independence of R'!
    let coef : Fin stop → ℚ := fun i =>
      if hi : i.val < a then -(d' ⟨i.val, hi⟩ : ℚ) else (z' (i.val - a) : ℚ)
    have hlin : ∀ c : Fin k, ∑ i : Fin stop, coef i * (R' ⟨i.val, by omega⟩ c : ℚ) = 0 := fun c => by
      have hv1 : (v c : ℚ) = ∑ t ∈ Finset.range (stop - a), if ht : t < stop - a then (z' t : ℚ) * (R' ⟨a + t, by omega⟩ c : ℚ) else 0 := by
        dsimp only [v]; push_cast; exact Finset.sum_congr rfl fun t ht => by simp only [Finset.mem_range.mp ht, dite_true]
      have hv2 : (v c : ℚ) = ∑ j : Fin a, (d' j : ℚ) * (R' ⟨j.val, by omega⟩ c : ℚ) := by
        rw [hd' c]; push_cast; rfl
      have h1 : (∑ i : Fin stop, coef i * (R' ⟨i.val, by omega⟩ c : ℚ)) =
          ∑ i ∈ Finset.range stop, if hi : i < stop then coef ⟨i, hi⟩ * (R' ⟨i, by omega⟩ c : ℚ) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, dite_true]
      have hsplit : ∀ f : Nat → ℚ, ∑ i ∈ Finset.range stop, f i =
          (∑ j ∈ Finset.range a, f j) + (∑ t ∈ Finset.range (stop - a), f (a + t)) := fun f => by
        conv_lhs => rw [show stop = a + (stop - a) by omega]
        exact Finset.sum_range_add f a (stop - a)
      rw [h1, hsplit]
      have hleft : (∑ j ∈ Finset.range a, if hi : j < stop then coef ⟨j, hi⟩ * (R' ⟨j, by omega⟩ c : ℚ) else 0) =
          -(∑ j : Fin a, (d' j : ℚ) * (R' ⟨j.val, by omega⟩ c : ℚ)) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          simp only [show j.val < stop by omega, dite_true, coef, j.isLt]; ring
      have hright : (∑ t ∈ Finset.range (stop - a), if hi : a + t < stop then coef ⟨a + t, hi⟩ * (R' ⟨a + t, by omega⟩ c : ℚ) else 0) =
          ∑ t ∈ Finset.range (stop - a), if ht : t < stop - a then (z' t : ℚ) * (R' ⟨a + t, by omega⟩ c : ℚ) else 0 :=
        Finset.sum_congr rfl fun t ht => by
          have htq := Finset.mem_range.mp ht
          simp only [htq, show a + t < stop by omega, dite_true, coef, show ¬(a + t < a) by omega,
            dite_false, Nat.add_sub_cancel_left]
      rw [hleft, hright, ← hv1, ← hv2]; ring
    have hall0 := rows_linear_indep R' hdet' hstop coef hlin
    obtain ⟨t, ht, htnz⟩ := hnz'
    have hct := hall0 ⟨a + t, by omega⟩
    simp only [coef, show ¬(a + t < a) by omega, dite_false, Nat.add_sub_cancel_left, Int.cast_eq_zero] at hct
    exact htnz hct
  -- Show v_proj(R, z) = v_proj(R', z') via uniqueness of orthogonal projection onto span(R 0..a-1)^⊥!
  obtain ⟨hdot1, horth1, ⟨w1, hw1⟩⟩ := normSq_proj_eq_fpProjQForm R hdet (by omega : a + (stop - a) ≤ k) z
  obtain ⟨hdot2, horth2, ⟨w2, hw2⟩⟩ := normSq_proj_eq_fpProjQForm R' hdet' (by omega : a + (stop - a) ≤ k) z'
  set vp1 := fun c => ∑ r ∈ Finset.range (stop - a),
    if hr : r < stop - a then
      ((z r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) (stop - a),
        if ht : t < stop - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) *
        bStar R (a + r) (by omega) c
    else 0
  set vp2 := fun c => ∑ r ∈ Finset.range (stop - a),
    if hr : r < stop - a then
      ((z' r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) (stop - a),
        if ht : t < stop - a then (z' t : ℚ) * gsMuQ R' (a + t) (a + r) (by omega) (by omega) else 0) *
        bStar R' (a + r) (by omega) c
    else 0
  have horth2_R : ∀ j (hj : j < a), gsDot vp2 (fun c => (R ⟨j, by omega⟩ c : ℚ)) = 0 := fun j hj => by
    have hmem : memPrefixSpanB R a (by omega) (R ⟨j, by omega⟩) :=
      ⟨fun t => if t.val = j then 1 else 0, fun c => by
        rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin a)]
        · simp
        · intro t _ hne; have : t.val ≠ j := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
    obtain ⟨d', hd'⟩ := (hspA (R ⟨j, by omega⟩)).mp hmem
    unfold gsDot
    have hrew : ∀ c : Fin k, vp2 c * (R ⟨j, by omega⟩ c : ℚ) =
        ∑ t : Fin a, (d' t : ℚ) * (vp2 c * (R' ⟨t.val, by omega⟩ c : ℚ)) := fun c => by
      rw [hd' c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hrew]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← Finset.mul_sum]
    have h0 := horth2 t.val t.isLt
    unfold gsDot at h0; rw [h0, mul_zero]
  have hdiff_in_span : ∃ w : Fin a → ℚ, ∀ c : Fin k, vp1 c - vp2 c = ∑ j : Fin a, w j * (R ⟨j.val, by omega⟩ c : ℚ) := by
    have hR'inR : ∀ j : Fin a, ∃ d : Fin a → ℤ, ∀ c : Fin k,
        R' ⟨j.val, by omega⟩ c = ∑ l : Fin a, d l * R ⟨l.val, by omega⟩ c := fun j =>
      (hspA (R' ⟨j.val, by omega⟩)).mpr ⟨fun t => if t = j then 1 else 0, fun c => by simp⟩
    choose D' hD' using hR'inR
    refine ⟨fun l => -(cR ⟨l.val, by omega⟩ : ℚ) - w1 l + ∑ j : Fin a, w2 j * (D' j l : ℚ), fun c => ?_⟩
    have hv_eq1 : (v c : ℚ) = (∑ l : Fin a, (cR ⟨l.val, by omega⟩ : ℚ) * (R ⟨l.val, by omega⟩ c : ℚ)) +
        (∑ t ∈ Finset.range (stop - a), if ht : t < stop - a then (z t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) := by
      rw [hcR c]; push_cast
      have h1 : (∑ i : Fin stop, (cR i : ℚ) * (R ⟨i.val, by omega⟩ c : ℚ)) =
          ∑ i ∈ Finset.range stop, if hi : i < stop then (cR ⟨i, hi⟩ : ℚ) * (R ⟨i, by omega⟩ c : ℚ) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp only [i.isLt, dite_true]
      have hsplit : ∀ f : Nat → ℚ, ∑ i ∈ Finset.range stop, f i =
          (∑ l ∈ Finset.range a, f l) + (∑ t ∈ Finset.range (stop - a), f (a + t)) := fun f => by
        conv_lhs => rw [show stop = a + (stop - a) by omega]
        exact Finset.sum_range_add f a (stop - a)
      rw [h1, hsplit]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun l _ => by simp only [show l.val < stop by omega, dite_true]
      · exact Finset.sum_congr rfl fun t ht => by
          have htq := Finset.mem_range.mp ht
          simp only [htq, show a + t < stop by omega, dite_true, z]
    have hv_eq2 : (v c : ℚ) = ∑ t ∈ Finset.range (stop - a), if ht : t < stop - a then (z' t : ℚ) * (R' ⟨a + t, by omega⟩ c : ℚ) else 0 := by
      dsimp only [v]; push_cast; exact Finset.sum_congr rfl fun t ht => by simp only [Finset.mem_range.mp ht, dite_true]
    have hw2_R : ∑ j : Fin a, w2 j * (R' ⟨j.val, by omega⟩ c : ℚ) =
        ∑ l : Fin a, (∑ j : Fin a, w2 j * (D' j l : ℚ)) * (R ⟨l.val, by omega⟩ c : ℚ) := by
      have : ∀ j : Fin a, w2 j * (R' ⟨j.val, by omega⟩ c : ℚ) =
          ∑ l : Fin a, w2 j * (D' j l : ℚ) * (R ⟨l.val, by omega⟩ c : ℚ) := fun j => by
        rw [hD' j c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      simp_rw [this]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
    have h1 := hw1 c; have h2 := hw2 c
    have hsub_eq : vp1 c - vp2 c =
        -(∑ l : Fin a, (cR ⟨l.val, by omega⟩ : ℚ) * (R ⟨l.val, by omega⟩ c : ℚ)) -
        (∑ l : Fin a, w1 l * (R ⟨l.val, by omega⟩ c : ℚ)) +
        (∑ l : Fin a, (∑ j : Fin a, w2 j * (D' j l : ℚ)) * (R ⟨l.val, by omega⟩ c : ℚ)) := by
      linarith [hv_eq1, hv_eq2, hw2_R, h1, h2]
    rw [hsub_eq, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hvp_eq : vp1 = vp2 := eq_of_orth_and_diff_in_span (by omega) horth1 horth2_R hdiff_in_span
  exact ⟨z, hnz, by rw [← hdot1, ← hdot2, hvp_eq]⟩

/-- **Primal Cleanliness Invariance**: `PrimalCleanFP` on `[a, stop)` is preserved under ANY basis
change with `PrefixSpanEqB R R' a`, `PrefixSpanEqB R R' stop`, and `bD R' (a + 1) ≤ bD R (a + 1)`! -/
theorem primalCleanFP_of_prefixSpanEqB {num den k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega))
    (hspS : PrefixSpanEqB R R' stop hstop)
    (hbD_le : bD (gramMat R') (a + 1) ≤ bD (gramMat R) (a + 1))
    (hclean : PrimalCleanFP num den R a stop) :
    PrimalCleanFP num den R' a stop := by
  intro _ _ z' hnz'
  obtain ⟨z, hnz, hEq⟩ := exists_eq_fpProjQForm_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS z' hnz'
  have hcl := hclean ha hstop z hnz
  rw [hEq] at hcl
  have hgs_le : gsSqQ R' a (by omega) ≤ gsSqQ R a (by omega) := by
    rw [gsSqQ_eq_bD_div R' hdet' (by omega), gsSqQ_eq_bD_div R hdet (by omega),
        bD_eq_of_prefixSpanEqB_fp hdet (by omega) hspA]
    have hpos : (0 : ℚ) < (bD (gramMat R) a : ℚ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbD_le) hpos.le
  nlinarith [show (0 : ℚ) ≤ (num : ℚ) from Nat.cast_nonneg _]

/-- Key dual vector transport: under `PrefixSpanEqB R R' a` and `PrefixSpanEqB R R' stop`, every
nonzero dual vector `dualVecOfU R' a (stop - a) u'` equals `dualVecOfU R a (stop - a) u` for
some nonzero integer vector `u`! -/
theorem exists_eq_dualVecOfU_of_prefixSpanEqB {k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega)) (hspS : PrefixSpanEqB R R' stop hstop)
    (u' : Nat → ℤ) (hnz' : ∃ t < stop - a, u' t ≠ 0) :
    ∃ u : Nat → ℤ, (∃ t < stop - a, u t ≠ 0) ∧
      dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) =
      dualVecOfU R' a (stop - a) (by omega) (fun r => if r < stop - a then (u' r : ℝ) else 0) := by
  let u'R : Nat → ℝ := fun r => if r < stop - a then (u' r : ℝ) else 0
  let y : Fin k → ℝ := dualVecOfU R' a (stop - a) (by omega) u'R
  have hy_dot := dualVecOfU_dot_row (R := R') (a := a) (K := stop - a) (by omega) hdet' u'R
  have hRinR' : ∀ i : Fin stop, ∃ c : Fin stop → ℤ, ∀ col : Fin k,
      R ⟨i.val, by omega⟩ col = ∑ j : Fin stop, c j * R' ⟨j.val, by omega⟩ col := fun i =>
    (hspS (R ⟨i.val, by omega⟩)).mp ⟨fun t => if t = i then 1 else 0, fun col => by simp⟩
  choose C hC using hRinR'
  let u : Nat → ℤ := fun r =>
    if hr : r < stop - a then
      ∑ j : Fin stop, if a ≤ j.val then C ⟨a + r, by omega⟩ j * u' (j.val - a) else 0
    else 0
  have hy_dot_R_lt : ∀ j : Fin k, j.val < a → ∑ c : Fin k, y c * (R j c : ℝ) = 0 := fun j hj => by
    have hmem : memPrefixSpanB R a (by omega) (R j) :=
      ⟨fun t => if t.val = j.val then 1 else 0, fun c => by
        rw [Finset.sum_eq_single (⟨j.val, hj⟩ : Fin a)]
        · simp
        · intro t _ hne; have : t.val ≠ j.val := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
    obtain ⟨d', hd'⟩ := (hspA (R j)).mp hmem
    have hrew : ∀ c : Fin k, y c * (R j c : ℝ) = ∑ t : Fin a, (d' t : ℝ) * (y c * (R' ⟨t.val, by omega⟩ c : ℝ)) := fun c => by
      rw [hd' c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hrew]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => by rw [← Finset.mul_sum, hy_dot.1 ⟨t.val, by omega⟩ t.isLt, mul_zero]
  have hy_dot_R_ge : ∀ r (hr : r < stop - a), ∑ c : Fin k, y c * (R ⟨a + r, by omega⟩ c : ℝ) = (u r : ℝ) := fun r hr => by
    have hrew : ∀ c : Fin k, y c * (R ⟨a + r, by omega⟩ c : ℝ) =
        ∑ j : Fin stop, (C ⟨a + r, by omega⟩ j : ℝ) * (y c * (R' ⟨j.val, by omega⟩ c : ℝ)) := fun c => by
      rw [hC ⟨a + r, by omega⟩ c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]; rw [Finset.sum_comm]
    have hterm : ∀ j : Fin stop, (∑ c : Fin k, (C ⟨a + r, by omega⟩ j : ℝ) * (y c * (R' ⟨j.val, by omega⟩ c : ℝ))) =
        if a ≤ j.val then (C ⟨a + r, by omega⟩ j : ℝ) * (u' (j.val - a) : ℝ) else 0 := fun j => by
      rw [← Finset.mul_sum]
      by_cases hja : a ≤ j.val
      · have hjEq : (⟨j.val, by omega⟩ : Fin k) = ⟨a + (j.val - a), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hjEq, hy_dot.2 (j.val - a) (by omega)]
        simp only [u'R, show j.val - a < stop - a by omega, hja, ↓reduceIte]
      · rw [hy_dot.1 ⟨j.val, by omega⟩ (show j.val < a by omega), mul_zero, ite_eq_right hja]
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    simp only [u, hr, dite_true, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hnz : ∃ r < stop - a, u r ≠ 0 := by
    by_contra h0; push Not at h0
    obtain ⟨t, ht, htnz⟩ := hnz'
    have hmem : memPrefixSpanB R' stop hstop (R' ⟨a + t, by omega⟩) :=
      ⟨fun i => if i.val = a + t then 1 else 0, fun c => by
        rw [Finset.sum_eq_single (⟨a + t, by omega⟩ : Fin stop)]
        · simp
        · intro i _ hne; have : i.val ≠ a + t := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
    obtain ⟨d, hd⟩ := (hspS (R' ⟨a + t, by omega⟩)).mpr hmem
    have hdot0 : ∑ c : Fin k, y c * (R' ⟨a + t, by omega⟩ c : ℝ) = 0 := by
      have hrew : ∀ c : Fin k, y c * (R' ⟨a + t, by omega⟩ c : ℝ) =
          ∑ i : Fin stop, (d i : ℝ) * (y c * (R ⟨i.val, by omega⟩ c : ℝ)) := fun c => by
        rw [hd c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hrew]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum]
      by_cases hia : i.val < a
      · rw [hy_dot_R_lt ⟨i.val, by omega⟩ hia, mul_zero]
      · have hiEq : (⟨i.val, by omega⟩ : Fin k) = ⟨a + (i.val - a), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hiEq, hy_dot_R_ge (i.val - a) (by omega), h0 (i.val - a) (by omega), Int.cast_zero, mul_zero]
    rw [hy_dot.2 t ht] at hdot0
    simp only [u'R, ht, ↓reduceIte, Int.cast_eq_zero] at hdot0
    exact htnz hdot0
  -- Show `dualVecOfU R u = y`: both lie in span_ℝ(R 0..stop-1) and have identical dots with ALL R 0..stop-1!
  let y1 : Fin k → ℝ := dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0)
  have hy1_dot := dualVecOfU_dot_row (R := R) (a := a) (K := stop - a) (by omega) hdet
    (fun r => if r < stop - a then (u r : ℝ) else 0)
  have hdiff_orth : ∀ i : Fin stop, ∑ c : Fin k, (y1 c - y c) * (R ⟨i.val, by omega⟩ c : ℝ) = 0 := fun i => by
    have hsub : ∑ c : Fin k, (y1 c - y c) * (R ⟨i.val, by omega⟩ c : ℝ) =
        (∑ c : Fin k, y1 c * (R ⟨i.val, by omega⟩ c : ℝ)) -
        (∑ c : Fin k, y c * (R ⟨i.val, by omega⟩ c : ℝ)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsub]
    by_cases hia : i.val < a
    · rw [hy1_dot.1 ⟨i.val, by omega⟩ hia, hy_dot_R_lt ⟨i.val, by omega⟩ hia, sub_self]
    · have hiEq : (⟨i.val, by omega⟩ : Fin k) = ⟨a + (i.val - a), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hiEq, hy1_dot.2 (i.val - a) (by omega), hy_dot_R_ge (i.val - a) (by omega)]
      simp [show i.val - a < stop - a by omega]
  -- Both y1 and y lie in span_ℝ(R 0..stop-1) (since each bStar R (a+s) ∈ span_ℝ(R 0..stop-1) and bStar R' (a+s) ∈ span_ℝ(R' 0..stop-1) = span_ℝ(R 0..stop-1))
  have hin_span : ∀ (M : Fin k → Fin k → ℤ) (v : Fin k → ℝ),
      (∃ coef : Fin stop → ℝ, ∀ c, v c = ∑ i : Fin stop, coef i * (M ⟨i.val, by omega⟩ c : ℝ)) →
      PrefixSpanEqB R M stop hstop →
      ∃ coefR : Fin stop → ℝ, ∀ c, v c = ∑ i : Fin stop, coefR i * (R ⟨i.val, by omega⟩ c : ℝ) := by
    intro M v ⟨coef, hv⟩ hspM
    have hMinR : ∀ i : Fin stop, ∃ d : Fin stop → ℤ, ∀ c : Fin k,
        M ⟨i.val, by omega⟩ c = ∑ j : Fin stop, d j * R ⟨j.val, by omega⟩ c := fun i =>
      (hspM (M ⟨i.val, by omega⟩)).mpr ⟨fun t => if t = i then 1 else 0, fun c => by simp⟩
    choose D hD using hMinR
    refine ⟨fun j => ∑ i : Fin stop, coef i * (D i j : ℝ), fun c => ?_⟩
    rw [hv c]
    have hrew : ∀ i : Fin stop, coef i * (M ⟨i.val, by omega⟩ c : ℝ) =
        ∑ j : Fin stop, coef i * (D i j : ℝ) * (R ⟨j.val, by omega⟩ c : ℝ) := fun i => by
      rw [hD i c]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrew]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have hdual_in_span : ∀ (M : Fin k → Fin k → ℤ) (uM : Nat → ℝ),
      ∃ coef : Fin stop → ℝ, ∀ c : Fin k,
        dualVecOfU M a (stop - a) (by omega) uM c = ∑ i : Fin stop, coef i * (M ⟨i.val, by omega⟩ c : ℝ) := by
    intro M uM
    have hbs : ∀ s : Fin (stop - a), ∃ d : Fin (a + s.val + 1) → ℚ, ∀ c : Fin k,
        bStar M (a + s.val) (by omega) c = ∑ t : Fin (a + s.val + 1), d t * (M ⟨t.val, by omega⟩ c : ℚ) :=
      fun s => bStar_in_span_rows M (a + s.val) (by omega)
    choose D hD using hbs
    let LM : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ M (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let wM := fwdSub LM uM
    refine ⟨fun i => ∑ s : Fin (stop - a),
      (wM s.val / (gsSqQ M (a + s.val) (by omega) : ℝ)) *
        (if hi : i.val ≤ a + s.val then (D s ⟨i.val, by omega⟩ : ℝ) else 0), fun c => ?_⟩
    unfold dualVecOfU
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [s.isLt, dite_true]
    have hDc : (bStar M (a + s.val) (by omega) c : ℝ) =
        ∑ t : Fin (a + s.val + 1), (D s t : ℝ) * (M ⟨t.val, by omega⟩ c : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) (hD s c); simpa using this
    rw [hDc, Finset.mul_sum]
    have hsub : (∑ i : Fin stop,
          wM s.val / (gsSqQ M (a + s.val) (by omega) : ℝ) *
            (if hi : i.val ≤ a + s.val then (D s ⟨i.val, by omega⟩ : ℝ) else 0) *
            (M ⟨i.val, by omega⟩ c : ℝ)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin stop => i.val ≤ a + s.val),
          wM s.val / (gsSqQ M (a + s.val) (by omega) : ℝ) *
            ((if hi : i.val ≤ a + s.val then (D s ⟨i.val, by omega⟩ : ℝ) else 0) * (M ⟨i.val, by omega⟩ c : ℝ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun i _ => by ring
      · intro i _ hnot
        have hgt : ¬(i.val ≤ a + s.val) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hgt]
    rw [hsub]
    refine Finset.sum_bij (fun t _ => (⟨t.val, by omega⟩ : Fin stop)) ?_ ?_ ?_ ?_
    · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi; exact ⟨⟨i.val, by have := (Finset.mem_filter.mp hi).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro t _; dsimp only; simp only [show t.val ≤ a + s.val by omega, dite_true, Fin.eta]; rfl
  obtain ⟨c1, hc1⟩ := hdual_in_span R (fun r => if r < stop - a then (u r : ℝ) else 0)
  obtain ⟨c2, hc2⟩ := hin_span R' y (hdual_in_span R' u'R) hspS
  have hnorm0 : ∑ c : Fin k, (y1 c - y c) ^ 2 = 0 := by
    have hrew : ∀ c : Fin k, (y1 c - y c) ^ 2 =
        ∑ i : Fin stop, (c1 i - c2 i) * ((y1 c - y c) * (R ⟨i.val, by omega⟩ c : ℝ)) := fun c => by
      have hdiff : y1 c - y c = ∑ i : Fin stop, (c1 i - c2 i) * (R ⟨i.val, by omega⟩ c : ℝ) := by
        have h1' : y1 c = ∑ i : Fin stop, c1 i * (R ⟨i.val, by omega⟩ c : ℝ) := hc1 c
        rw [h1', hc2 c, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      calc (y1 c - y c) ^ 2 = (y1 c - y c) * (y1 c - y c) := sq _
        _ = (y1 c - y c) * ∑ i : Fin stop, (c1 i - c2 i) * (R ⟨i.val, by omega⟩ c : ℝ) := by rw [hdiff]
        _ = ∑ i : Fin stop, (c1 i - c2 i) * ((y1 c - y c) * (R ⟨i.val, by omega⟩ c : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hrew]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hdiff_orth i, mul_zero]
  have hy_eq : y1 = y := by
    funext c
    have hsq0 : (y1 c - y c) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun i : Fin k => (y1 i - y i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ c)
      linarith [sq_nonneg (y1 c - y c)]
    linarith [sq_eq_zero_iff.mp hsq0]
  exact ⟨u, hnz, hy_eq⟩

/-- **Dual Cleanliness Invariance**: `DualCleanFP` on `[a, stop)` is preserved under ANY basis
change with `PrefixSpanEqB R R' a`, `PrefixSpanEqB R R' stop`, and `bD R' (stop - 1) ≤ bD R (stop - 1)`! -/
theorem dualCleanFP_of_prefixSpanEqB {num den k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega))
    (hspS : PrefixSpanEqB R R' stop hstop)
    (hbD_le : bD (gramMat R') (stop - 1) ≤ bD (gramMat R) (stop - 1))
    (hclean : DualCleanFP num den R a stop) :
    DualCleanFP num den R' a stop := by
  intro _ _ u' hnz'
  obtain ⟨u, hnz, hEq⟩ := exists_eq_dualVecOfU_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS u' hnz'
  have hcl := hclean ha hstop u hnz
  rw [hEq] at hcl
  have hgs_ge : (gsSqQ R (stop - 1) (by omega) : ℝ) ≤ (gsSqQ R' (stop - 1) (by omega) : ℝ) := by
    rw [gsSqQ_eq_bD_div R hdet (by omega), gsSqQ_eq_bD_div R' hdet' (by omega),
        show stop - 1 + 1 = stop by omega, bD_eq_of_prefixSpanEqB_fp hdet hstop hspS]
    push_cast
    have hnum_nn : (0 : ℝ) ≤ (bD (gramMat R) stop : ℝ) := by exact_mod_cast (bD_gram_pos R hdet hstop).le
    have hden'_pos : (0 : ℝ) < (bD (gramMat R') (stop - 1) : ℝ) := by
      exact_mod_cast bD_gram_pos R' hdet' (by omega)
    exact div_le_div_of_nonneg_left hnum_nn hden'_pos (by exact_mod_cast hbD_le)
  have hsum_nn : 0 ≤ ∑ c : Fin k, dualVecOfU R' a (stop - a) (by omega)
      (fun r => if r < stop - a then (u' r : ℝ) else 0) c ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul : (den : ℝ) * (gsSqQ R (stop - 1) (by omega) : ℝ) *
        (∑ c : Fin k, dualVecOfU R' a (stop - a) (by omega) (fun r => if r < stop - a then (u' r : ℝ) else 0) c ^ 2) ≤
      (den : ℝ) * (gsSqQ R' (stop - 1) (by omega) : ℝ) *
        (∑ c : Fin k, dualVecOfU R' a (stop - a) (by omega) (fun r => if r < stop - a then (u' r : ℝ) else 0) c ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgs_ge (Nat.cast_nonneg _)) hsum_nn
  exact hcl.trans hmul

/-! ## Section 3: Barrier Domino Induction (Primal Upward & Dual Downward) -/

/-- **1-Step Primal Domino**: If `[a, stop)` was `PrimalCleanFP 9529 10000`, `PrefixSpanEqB` holds
at `a` and `stop`, and `SpanOrDropB 9501 10000` holds at `a + 1`, then `bD (a + 1)` CANNOT drop!
Hence `PrefixSpanEqB` holds at `a + 1` AND `PrimalCleanFP 9529 10000` is preserved on `[a, stop)`! -/
theorem fp_primal_domino_step {k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega))
    (hspS : PrefixSpanEqB R R' stop hstop)
    (hclean : PrimalCleanFP 9529 10000 R a stop)
    (hsod : SpanOrDropB 9501 10000 R R' (a + 1) (by omega)) :
    (bD (gramMat R') (a + 1) = bD (gramMat R) (a + 1) ∧ PrefixSpanEqB R R' (a + 1) (by omega)) ∧
    PrimalCleanFP 9529 10000 R' a stop := by
  rcases hsod with hpres | hdrop
  · exact ⟨hpres, primalCleanFP_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS hpres.1.le hclean⟩
  · -- Contradiction: e_0 of R' on [a, stop) has projected norm = gsSqQ R' a < (9501/10000) * gsSqQ R a!
    exfalso
    let e0 : Nat → ℤ := fun t => if t = 0 then 1 else 0
    have hnz0 : ∃ t < stop - a, e0 t ≠ 0 := ⟨0, by omega, by simp [e0]⟩
    obtain ⟨z, hnz, hEq⟩ := exists_eq_fpProjQForm_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS e0 hnz0
    have he0_val : fpProjQForm R' a (stop - a) (by omega) e0 = gsSqQ R' a (by omega) := by
      unfold fpProjQForm
      rw [Finset.sum_eq_single 0]
      · simp only [show 0 < stop - a by omega, dite_true, Nat.add_zero, e0, ↓reduceIte, Int.cast_one]
        have hz : (∑ t ∈ Finset.Ico 1 (stop - a),
            if ht : t < stop - a then ((if t = 0 then (1 : ℤ) else 0 : ℤ) : ℚ) *
              gsMuQ R' (a + t) a (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have := (Finset.mem_Ico.mp ht).1; simp [show t ≠ 0 by omega]
        rw [hz]; ring
      · intro r hr hne
        have hrq := Finset.mem_range.mp hr
        simp only [hrq, dite_true, e0, hne, ↓reduceIte, Int.cast_zero, zero_add]
        have hz : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then ((if t = 0 then (1 : ℤ) else 0 : ℤ) : ℚ) *
              gsMuQ R' (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have := (Finset.mem_Ico.mp ht).1; simp [show t ≠ 0 by omega]
        rw [hz]; ring
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hcl := hclean ha hstop z hnz
    rw [hEq, he0_val, gsSqQ_eq_bD_div R hdet (by omega), gsSqQ_eq_bD_div R' hdet' (by omega),
        bD_eq_of_prefixSpanEqB_fp hdet (by omega) hspA] at hcl
    have hpos_a : (0 : ℚ) < (bD (gramMat R) a : ℚ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
    have hpos_a1 : (0 : ℚ) < (bD (gramMat R) (a + 1) : ℚ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
    have hdropQ : (10000 : ℚ) * (bD (gramMat R') (a + 1) : ℚ) < (9501 : ℚ) * (bD (gramMat R) (a + 1) : ℚ) := by
      exact_mod_cast hdrop
    have hcl_mul : (9529 : ℚ) * (bD (gramMat R) (a + 1) : ℚ) ≤ (10000 : ℚ) * (bD (gramMat R') (a + 1) : ℚ) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hpos_a] at hcl
      exact hcl
    linarith

/-- **1-Step Dual Domino**: If `[a, stop)` was `DualCleanFP 9529 10000`, `PrefixSpanEqB` holds
at `a` and `stop`, and `SpanOrDropB 9501 10000` holds at `stop - 1`, then `bD (stop - 1)` CANNOT drop!
Hence `PrefixSpanEqB` holds at `stop - 1` AND `DualCleanFP 9529 10000` is preserved on `[a, stop)`! -/
theorem fp_dual_domino_step {k a stop : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega))
    (hspS : PrefixSpanEqB R R' stop hstop)
    (hclean : DualCleanFP 9529 10000 R a stop)
    (hsod : SpanOrDropB 9501 10000 R R' (stop - 1) (by omega)) :
    (bD (gramMat R') (stop - 1) = bD (gramMat R) (stop - 1) ∧ PrefixSpanEqB R R' (stop - 1) (by omega)) ∧
    DualCleanFP 9529 10000 R' a stop := by
  rcases hsod with hpres | hdrop
  · exact ⟨hpres, dualCleanFP_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS hpres.1.le hclean⟩
  · exfalso
    let eLast : Nat → ℤ := fun t => if t = stop - a - 1 then 1 else 0
    have hnzL : ∃ t < stop - a, eLast t ≠ 0 := ⟨stop - a - 1, by omega, by simp [eLast]⟩
    obtain ⟨u, hnz, hEq⟩ := exists_eq_dualVecOfU_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS eLast hnzL
    have heLast_norm : ∑ c : Fin k, dualVecOfU R' a (stop - a) (by omega)
        (fun r => if r < stop - a then (eLast r : ℝ) else 0) c ^ 2 =
        1 / (gsSqQ R' (stop - 1) (by omega) : ℝ) := by
      rw [dualVecOfU_normSq (by omega) hdet']
      let L' : Nat → Nat → ℝ := fun i j =>
        if h : i < stop - a ∧ j < stop - a then (gsMuQ R' (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
      let uR : Nat → ℝ := fun r => if r < stop - a then (eLast r : ℝ) else 0
      have hfw0 : ∀ t < stop - a - 1, fwdSub L' uR t = 0 := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          rw [fwdSub]
          have hu0 : uR t = 0 := by simp [uR, eLast, show t ≠ stop - a - 1 by omega]
          rw [hu0, zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun j _ => by
            have hj := Finset.mem_range.mp j.2
            rw [ih j.1 hj (by omega), mul_zero]
      have hfwL : fwdSub L' uR (stop - a - 1) = 1 := by
        rw [fwdSub]
        have hu1 : uR (stop - a - 1) = 1 := by simp [uR, eLast, show stop - a - 1 < stop - a by omega]
        rw [hu1, sub_eq_self]
        refine Finset.sum_eq_zero fun j _ => by rw [hfw0 j.1 (Finset.mem_range.mp j.2), mul_zero]
      rw [Finset.sum_eq_single (stop - a - 1)]
      · rw [hfwL, one_pow, gsSq_rowToCol_eq_gsSqQ R' hdet' (by omega), gsSqQ_congr (j := stop - 1) (by omega)]
      · intro s hs hne
        have hs' := Finset.mem_range.mp hs
        rw [hfw0 s (by omega)]; ring
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hcl := hclean ha hstop u hnz
    rw [hEq, heLast_norm, gsSqQ_eq_bD_div R hdet (by omega), gsSqQ_eq_bD_div R' hdet' (by omega),
        show stop - 1 + 1 = stop by omega, bD_eq_of_prefixSpanEqB_fp hdet hstop hspS] at hcl
    push_cast at hcl
    have hpos_s : (0 : ℝ) < (bD (gramMat R) stop : ℝ) := by exact_mod_cast bD_gram_pos R hdet hstop
    have hpos_s1 : (0 : ℝ) < (bD (gramMat R) (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R hdet (by omega)
    have hpos_s1' : (0 : ℝ) < (bD (gramMat R') (stop - 1) : ℝ) := by exact_mod_cast bD_gram_pos R' hdet' (by omega)
    have hdropR : (10000 : ℝ) * (bD (gramMat R') (stop - 1) : ℝ) < (9501 : ℝ) * (bD (gramMat R) (stop - 1) : ℝ) := by
      exact_mod_cast hdrop
    have hsimp : (10000 : ℝ) * ((bD (gramMat R) stop : ℝ) / (bD (gramMat R) (stop - 1) : ℝ)) *
        (1 / ((bD (gramMat R) stop : ℝ) / (bD (gramMat R') (stop - 1) : ℝ))) =
        (10000 : ℝ) * (bD (gramMat R') (stop - 1) : ℝ) / (bD (gramMat R) (stop - 1) : ℝ) := by
      field_simp [hpos_s.ne', hpos_s1.ne', hpos_s1'.ne']
    rw [hsimp, le_div_iff₀ hpos_s1] at hcl
    linarith

/-- **Downward Dual Domino Cascade** (Phase 1 & Phase 2 of `SlideDual`):
preserves `DualCleanFP 9529 10000 R' lo (r + 1)` and proves `PrefixSpanEqB R R' r` for every `r ∈ [rLo, rHi)`! -/
theorem fp_dual_domino_down {k lo rLo rHi : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hlo : lo < rLo) (hle : rLo ≤ rHi) (hhi : rHi ≤ k)
    (hspLo : PrefixSpanEqB R R' lo (by omega))
    (hspHi : PrefixSpanEqB R R' rHi hhi)
    (hclean : ∀ r, rLo ≤ r → r < rHi → DualCleanFP 9529 10000 R lo (r + 1))
    (hsod : ∀ r, rLo ≤ r → (hr : r < rHi) → SpanOrDropB 9501 10000 R R' r (by omega)) :
    (∀ r, rLo ≤ r → (hr : r ≤ rHi) → PrefixSpanEqB R R' r (by omega)) ∧
    (∀ r, rLo ≤ r → r < rHi → DualCleanFP 9529 10000 R' lo (r + 1)) := by
  have hmain : ∀ d, (hd : d ≤ rHi - rLo) →
      PrefixSpanEqB R R' (rHi - d) (by omega) ∧
      ∀ r, rHi - d ≤ r → r < rHi → DualCleanFP 9529 10000 R' lo (r + 1) := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.sub_zero] using ⟨hspHi, fun r h1 h2 => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨hsp_prev, hcl_prev⟩ := ih (by omega)
      let r := rHi - (d + 1)
      have hr_succ : r + 1 = rHi - d := by dsimp [r]; omega
      have hstep := fp_dual_domino_step hdet hdet' (a := lo) (stop := r + 1) (by dsimp [r]; omega) (by dsimp [r]; omega)
        hspLo (by simpa only [hr_succ] using hsp_prev) (hclean r (by dsimp [r]; omega) (by dsimp [r]; omega))
        (by simpa only [Nat.add_sub_cancel] using hsod r (by dsimp [r]; omega) (by dsimp [r]; omega))
      have hsp_r : PrefixSpanEqB R R' r (by dsimp [r]; omega) := by simpa only [Nat.add_sub_cancel] using hstep.1.2
      refine ⟨hsp_r, fun m hm1 hm2 => ?_⟩
      by_cases hmeq : m = r
      · subst hmeq; exact hstep.2
      · exact hcl_prev m (by dsimp [r] at hm1 hmeq; omega) hm2
  refine ⟨fun r hr1 hr2 => ?_, fun r hr1 hr2 => ?_⟩
  · have := (hmain (rHi - r) (by omega)).1
    simpa only [show rHi - (rHi - r) = r by omega] using this
  · have := (hmain (rHi - rLo) le_rfl).2 r (by omega) hr2
    exact this

/-- **Upward Primal Domino Cascade** (Phase 1 & Phase 2 of mirror `DualSlide`):
preserves `PrimalCleanFP 9529 10000 R' r hi` and proves `PrefixSpanEqB R R' (r + 1)` for every `r ∈ [rLo, rHi)`! -/
theorem fp_primal_domino_up {k rLo rHi hi : Nat} {R R' : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hle : rLo ≤ rHi) (hhi : rHi < hi) (hhik : hi ≤ k)
    (hspLo : PrefixSpanEqB R R' rLo (by omega))
    (hspHi : PrefixSpanEqB R R' hi hhik)
    (hclean : ∀ r, rLo ≤ r → r < rHi → PrimalCleanFP 9529 10000 R r hi)
    (hsod : ∀ r, rLo ≤ r → (hr : r < rHi) → SpanOrDropB 9501 10000 R R' (r + 1) (by omega)) :
    (∀ r, rLo ≤ r → (hr : r ≤ rHi) → PrefixSpanEqB R R' r (by omega)) ∧
    (∀ r, rLo ≤ r → r < rHi → PrimalCleanFP 9529 10000 R' r hi) := by
  have hmain : ∀ d, (hd : d ≤ rHi - rLo) →
      PrefixSpanEqB R R' (rLo + d) (by omega) ∧
      ∀ r, rLo ≤ r → r < rLo + d → PrimalCleanFP 9529 10000 R' r hi := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.add_zero] using ⟨hspLo, fun r h1 h2 => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨hsp_prev, hcl_prev⟩ := ih (by omega)
      let r := rLo + d
      have hstep := fp_primal_domino_step hdet hdet' (a := r) (stop := hi) (by dsimp [r]; omega) hhik
        hsp_prev hspHi (hclean r (by dsimp [r]; omega) (by dsimp [r]; omega)) (hsod r (by dsimp [r]; omega) (by dsimp [r]; omega))
      refine ⟨by simpa only [show r + 1 = rLo + (d + 1) by dsimp [r]; omega] using hstep.1.2,
        fun m hm1 hm2 => ?_⟩
      by_cases hmeq : m = r
      · subst hmeq; exact hstep.2
      · exact hcl_prev m hm1 (by dsimp [r] at hm2 hmeq; omega)
  refine ⟨fun r hr1 hr2 => ?_, fun r hr1 hr2 => ?_⟩
  · have := (hmain (r - rLo) (by omega)).1
    simpa only [show rLo + (r - rLo) = r by omega] using this
  · exact (hmain (rHi - rLo) le_rfl).2 r hr1 (by omega)

/-! ## Section 4: Cohn–Elkies (`d = 1..106`) & `SlideDualProfile106` Bridges -/

/-- Shrinking the right endpoint preserves `PrimalCleanFP` (zero-extension of integer vectors). -/
theorem primalCleanFP_shrink_right {num den k a stop' stop : Nat} {R : Fin k → Fin k → ℤ}
    (ha' : a < stop') (hle : stop' ≤ stop) (hstop : stop ≤ k)
    (hcl : PrimalCleanFP num den R a stop) :
    PrimalCleanFP num den R a stop' := by
  intro _ _ z hnz
  let zExt : Nat → ℤ := fun t => if t < stop' - a then z t else 0
  have hnzExt : ∃ t < stop - a, zExt t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz
    exact ⟨t, by omega, by simpa [zExt, ht] using htnz⟩
  have h1 := hcl (by omega) hstop zExt hnzExt
  have hEq : fpProjQForm R a (stop - a) (by omega) zExt = fpProjQForm R a (stop' - a) (by omega) z := by
    unfold fpProjQForm
    rw [← Finset.sum_subset (Finset.range_mono (show stop' - a ≤ stop - a by omega))]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      simp only [hr', show r < stop - a by omega, dite_true, zExt, ↓reduceIte]
      have hsub : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
            if ht : t < stop - a then ((if t < stop' - a then z t else 0 : ℤ) : ℚ) *
              gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) =
          ∑ t ∈ Finset.Ico (r + 1) (stop' - a),
            if ht : t < stop' - a then (z t : ℚ) * gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0 := by
        rw [← Finset.sum_subset (Finset.Ico_subset_Ico_right (show stop' - a ≤ stop - a by omega))]
        · refine Finset.sum_congr rfl fun t ht => by
            have ht2 := (Finset.mem_Ico.mp ht).2
            simp only [ht2, show t < stop - a by omega, dite_true, ↓reduceIte]
        · intro t ht hnot
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          have hge : ¬(t < stop' - a) := fun h => hnot (Finset.mem_Ico.mpr ⟨ht1, h⟩)
          simp [ht2, hge]
      rw [hsub]
    · intro r hr hnot
      have hr2 := Finset.mem_range.mp hr
      have hge : ¬(r < stop' - a) := fun h => hnot (Finset.mem_range.mpr h)
      simp only [hr2, dite_true, zExt, hge, ↓reduceIte, Int.cast_zero, zero_add]
      have hsum0 : (∑ t ∈ Finset.Ico (r + 1) (stop - a),
          if ht : t < stop - a then ((if t < stop' - a then z t else 0 : ℤ) : ℚ) *
            gsMuQ R (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ht1 := (Finset.mem_Ico.mp ht).1; have ht2 := (Finset.mem_Ico.mp ht).2
          simp [ht2, show ¬(t < stop' - a) by omega]
      rw [hsum0]; ring
  rwa [hEq] at h1

/-- Shifting a zero-padded input to `fwdSub` preserves exact values on `[d, stop - a)`. -/
private theorem fwdSub_shift_zero {k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (ha' : a ≤ a') (hst' : a' < stop) (hstop : stop ≤ k)
    {u u' : Nat → ℝ} (h0 : ∀ r < a' - a, u r = 0)
    (hsh : ∀ r < stop - a', u (a' - a + r) = u' r) :
    let L : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
    let L' : Nat → Nat → ℝ := fun i j =>
      if h : i < stop - a' ∧ j < stop - a' then (gsMuQ R (a' + i) (a' + j) (by omega) (by omega) : ℝ) else 0
    (∀ r < a' - a, fwdSub L u r = 0) ∧
    (∀ r < stop - a', fwdSub L u (a' - a + r) = fwdSub L' u' r) := by
  intro L L'
  have hpre0 : ∀ r < a' - a, fwdSub L u r = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [fwdSub, h0 r hr, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => by
        have hj := Finset.mem_range.mp j.2
        rw [ih j.1 hj (by omega), mul_zero]
  refine ⟨hpre0, ?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rw [fwdSub, fwdSub, hsh r hr]
    rw [Finset.sum_attach (Finset.range (a' - a + r)) (fun j => L (a' - a + r) j * fwdSub L u j),
        Finset.sum_attach (Finset.range r) (fun j => L' r j * fwdSub L' u' j)]
    congr 1
    rw [Finset.sum_range_add]
    have hz0 : ∑ j ∈ Finset.range (a' - a), L (a' - a + r) j * fwdSub L u j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hpre0 j (Finset.mem_range.mp hj), mul_zero]
    rw [hz0, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := Finset.mem_range.mp hj
    rw [ih j hjr (by omega)]
    have hL_eq : L (a' - a + r) (a' - a + j) = L' r j := by
      dsimp only [L, L']
      rw [dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩]
      congr 1
      have h1 : a + (a' - a + r) = a' + r := by omega
      have h2 : a + (a' - a + j) = a' + j := by omega
      unfold gsMuQ; congr 1
      · unfold gsDot; refine Finset.sum_congr rfl fun c _ => ?_
        have hb : bStar R (a + (a' - a + j)) (by omega) c = bStar R (a' + j) (by omega) c := by
          generalize_proofs p1 p2; revert p1 p2; rw [h2]; intros; rfl
        have hr1 : (R ⟨a + (a' - a + r), by omega⟩ c : ℚ) = (R ⟨a' + r, by omega⟩ c : ℚ) := by
          congr 2; exact Fin.ext h1
        dsimp only; rw [hr1, hb]
      · unfold gsDot; refine Finset.sum_congr rfl fun c _ => ?_
        have hb : bStar R (a + (a' - a + j)) (by omega) c = bStar R (a' + j) (by omega) c := by
          generalize_proofs p1 p2; revert p1 p2; rw [h2]; intros; rfl
        rw [hb]
    rw [hL_eq]

/-- Raising the left endpoint preserves `DualCleanFP` (zero-padding on `[a, a')`). -/
theorem dualCleanFP_raise_left {num den k a a' stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hle : a ≤ a') (ha' : a' < stop) (hstop : stop ≤ k)
    (hcl : DualCleanFP num den R a stop) :
    DualCleanFP num den R a' stop := by
  intro _ _ u' hnz'
  let u : Nat → ℤ := fun t => if a' - a ≤ t ∧ t < stop - a then u' (t - (a' - a)) else 0
  have hnz : ∃ t < stop - a, u t ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz'
    refine ⟨a' - a + t, by omega, ?_⟩
    simp only [u, show a' - a ≤ a' - a + t by omega, show a' - a + t < stop - a by omega, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact htnz
  have h1 := hcl (by omega) hstop u hnz
  have hnorm_eq :
      ∑ c : Fin k, dualVecOfU R a (stop - a) (by omega) (fun r => if r < stop - a then (u r : ℝ) else 0) c ^ 2 =
      ∑ c : Fin k, dualVecOfU R a' (stop - a') (by omega) (fun r => if r < stop - a' then (u' r : ℝ) else 0) c ^ 2 := by
    rw [dualVecOfU_normSq (by omega) hdet, dualVecOfU_normSq (by omega) hdet]
    obtain ⟨h0, hsh⟩ := fwdSub_shift_zero (R := R) hle ha' hstop
      (u := fun r => if r < stop - a then (u r : ℝ) else 0)
      (u' := fun r => if r < stop - a' then (u' r : ℝ) else 0)
      (fun r hr => by by_cases hr' : r < stop - a <;> simp only [u, hr', show ¬(a' - a ≤ r) by omega, false_and, ↓reduceIte, Int.cast_zero])
      (fun r hr => by
        simp only [u, hr, show a' - a ≤ a' - a + r by omega, show a' - a + r < stop - a by omega,
          and_self, ↓reduceIte, Nat.add_sub_cancel_left])
    have hsplit : stop - a = (a' - a) + (stop - a') := by omega
    conv_lhs => rw [show Finset.range (stop - a) = Finset.range ((a' - a) + (stop - a')) from congrArg Finset.range hsplit, Finset.sum_range_add]
    have hz : ∑ s ∈ Finset.range (a' - a),
        fwdSub (fun i j => if h : i < stop - a ∧ j < stop - a then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0)
          (fun r => if r < stop - a then (u r : ℝ) else 0) s ^ 2 / gsSq (rowToCol R) (a + s) = 0 :=
      Finset.sum_eq_zero fun s hs => by rw [h0 s (Finset.mem_range.mp hs)]; ring
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    rw [hsh s hs', show a + (a' - a + s) = a' + s by omega]
  rwa [hnorm_eq] at h1

/-- Exact unit lower-triangular matrix inverse `LInv L i j` satisfying `L * LInv = I`. -/
noncomputable def unitTriInv (L : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  if h : j < i then
    -(∑ t ∈ (Finset.Ico j i).attach, L i t.1 * unitTriInv L t.1 j)
  else if j = i then 1 else 0
termination_by i - j
decreasing_by
  have ht := Finset.mem_Ico.mp t.2
  omega

theorem unitTriInv_self (L : Nat → Nat → ℝ) (i : Nat) : unitTriInv L i i = 1 := by
  rw [unitTriInv]; simp

theorem unitTriInv_gt (L : Nat → Nat → ℝ) {i j : Nat} (h : i < j) : unitTriInv L i j = 0 := by
  rw [unitTriInv]; simp [show ¬(j < i) by omega, show j ≠ i by omega]

theorem unitTriInv_lt (L : Nat → Nat → ℝ) {i j : Nat} (h : j < i) :
    unitTriInv L i j = -(∑ t ∈ Finset.Ico j i, L i t * unitTriInv L t j) := by
  rw [unitTriInv, dif_pos h, Finset.sum_attach (Finset.Ico j i) (fun t => L i t * unitTriInv L t j)]

/-- `fwdSub L u r = ∑_{j ≤ r} unitTriInv L r j * u j`. -/
theorem fwdSub_eq_sum_unitTriInv (L : Nat → Nat → ℝ) (u : Nat → ℝ) :
    ∀ r, fwdSub L u r = ∑ j ∈ Finset.range (r + 1), unitTriInv L r j * u j := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [fwdSub, Finset.sum_attach (Finset.range r) (fun j => L r j * fwdSub L u j),
        Finset.sum_range_succ, unitTriInv_self, one_mul]
    have hsub : ∑ t ∈ Finset.range r, L r t * fwdSub L u t =
        ∑ j ∈ Finset.range r, (∑ t ∈ Finset.Ico j r, L r t * unitTriInv L t j) * u j := by
      have h1 : ∑ t ∈ Finset.range r, L r t * fwdSub L u t =
          ∑ t ∈ Finset.range r, ∑ j ∈ Finset.range r,
            if j ≤ t then L r t * unitTriInv L t j * u j else 0 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htr := Finset.mem_range.mp ht
        rw [ih t htr, Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.range_mono (show t + 1 ≤ r by omega))]
        · exact Finset.sum_congr rfl fun j hj => by
            have hjt := Finset.mem_range.mp hj
            simp only [show j ≤ t by omega, ↓reduceIte]; ring
        · intro j _ hnot; simp only [Finset.mem_range] at hnot; simp [show ¬(j ≤ t) by omega]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr := Finset.mem_range.mp hj
      rw [Finset.sum_mul]
      rw [← Finset.sum_subset (s₁ := Finset.Ico j r) (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)]
      · exact Finset.sum_congr rfl fun t ht => by
          have hjt := (Finset.mem_Ico.mp ht).1
          simp only [hjt, ↓reduceIte]
      · intro t ht hnot
        have htr := Finset.mem_range.mp ht
        have hlt : ¬(j ≤ t) := fun h => hnot (Finset.mem_Ico.mpr ⟨h, htr⟩)
        simp [hlt]
    rw [hsub]
    have hneg : -(∑ j ∈ Finset.range r, (∑ t ∈ Finset.Ico j r, L r t * unitTriInv L t j) * u j) =
        ∑ j ∈ Finset.range r, unitTriInv L r j * u j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [unitTriInv_lt L (Finset.mem_range.mp hj)]; ring
    linarith

private theorem log_10000_div_9529_le : Real.log ((10000 : ℝ) / 9529) ≤ (809523 : ℝ) / 16777216 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (10000 : ℚ) / 9529 ≤ HermiteSVP.Bkz.expLowerRat 4 ((809523 : ℚ) / 16777216) := by
    norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 := HermiteSVP.Bkz.expLowerRat_le_exp
    (by norm_num : (0 : ℚ) ≤ (809523 : ℚ) / 16777216) 4
  have h1R : (((10000 : ℚ) / 9529 : ℚ) : ℝ) ≤ (HermiteSVP.Bkz.expLowerRat 4 ((809523 : ℚ) / 16777216) : ℝ) :=
    Rat.cast_le.mpr h1
  simpa [Rat.cast_div, Rat.cast_ofNat] using h1R.trans h2

private theorem log_287_div_200_le : Real.log ((287 : ℝ) / 200) ≤ (6059441 : ℝ) / 16777216 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 : (287 : ℚ) / 200 ≤ HermiteSVP.Bkz.expLowerRat 7 ((6059441 : ℚ) / 16777216) := by
    norm_num [HermiteSVP.Bkz.expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h2 := HermiteSVP.Bkz.expLowerRat_le_exp
    (by norm_num : (0 : ℚ) ≤ (6059441 : ℚ) / 16777216) 7
  have h1R : (((287 : ℚ) / 200 : ℚ) : ℝ) ≤ (HermiteSVP.Bkz.expLowerRat 7 ((6059441 : ℚ) / 16777216) : ℝ) :=
    Rat.cast_le.mpr h1
  simpa [Rat.cast_div, Rat.cast_ofNat] using h1R.trans h2

/-- Totalized real squared Gram–Schmidt norm `gsSqR R i` (avoids dependent proofs inside `∏`/`log`). -/
noncomputable def gsSqR {k : Nat} (R : Fin k → Fin k → ℤ) (i : Nat) : ℝ :=
  if hi : i < k then (gsSqQ R i hi : ℝ) else 1

theorem gsSqR_eq {k : Nat} (R : Fin k → Fin k → ℤ) {i : Nat} (hi : i < k) :
    gsSqR R i = (gsSqQ R i hi : ℝ) := dite_eq_left hi

theorem gsSqR_pos {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    {i : Nat} (hi : i < k) : 0 < gsSqR R i := by
  rw [gsSqR_eq R hi]; exact_mod_cast (bStar_props R hdet i hi).2.1

/-- Log-space primal Cohn–Elkies constraint directly from `PrimalCleanFP 9529 10000 R (base + i) (base + stop)`. -/
theorem log_primal_of_cleanFP {k base i stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hstop_le : base + stop ≤ k) (hi : i < stop)
    (hL2 : 2 ≤ stop - i) (hL106 : stop - i ≤ 114)
    (hclean : PrimalCleanFP 9529 10000 R (base + i) (base + stop))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u < stop, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := stop - i
    ((L - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) stop, d j ≤
      ((L * (lnGbCENat114 L + 809523) : Nat) : ℝ) / 16777216 := by
  intro L
  have hL_def : L = stop - i := rfl
  let σ : Fin L → ℝ := fun u => Real.sqrt (gsSqR R (base + i + u.val))
  have hσ_pos : ∀ u : Fin L, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega))
  have hσ_sq : ∀ u : Fin L, σ u ^ 2 = gsSqR R (base + i + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ R (base + i + t.val) (base + i + u.val) (by omega) (by omega) : ℝ) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular114 (by omega : 1 ≤ L) hL106 M hupper hdiag
  let z : Nat → ℤ := fun t => if ht : t < L then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < base + stop - (base + i), z t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [z, u.isLt] using this
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, z]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) L,
          if ht : t < L then (v ⟨t, ht⟩ : ℝ) * (gsMuQ R (base + i + t) (base + i + u.val) (by omega) (by omega) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp ht), t.isLt⟩
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro t ht
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega)), rfl⟩
      · intro t ht
        have hle : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp only [M, hle, ↓reduceIte, t.isLt, dite_true]; ring
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq R (by omega)]
    push_cast
    refine congrArg (fun s => (gsSqQ R (base + i + u.val) (by omega) : ℝ) * ((v u : ℝ) + s) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast]
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = gsSqR R (base + i + u.val) := fun u => by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one, hσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    refine Finset.prod_bij (fun u _ => i + u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
      exact ⟨⟨j - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _; congr 1; omega
  have hclR : (9529 : ℝ) * gsSqR R (base + i) ≤ (10000 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    have hcl := hclean (by omega) hstop_le z hnz
    have hsub : base + stop - (base + i) = L := by omega
    rw [fpProjQForm_congr_q (h₂ := by omega) hsub] at hcl
    rw [gsSqR_eq R (by omega)]
    exact_mod_cast hcl
  rw [hlhs_eq, hprod_diag] at hv_le
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u < stop, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico i stop, g j = (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hbase_le : gsSqR R (base + i) ^ L ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : gsSqR R (base + i) ≤
        ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) *
          (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have ha : gsSqR R (base + i) ≤ (10000 / 9529 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by linarith
      calc _ ≤ (10000 / 9529 : ℝ) * ((gammaBarRatCE114 L : ℝ) *
            (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by norm_num))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (gsSqR_pos R hdet (by omega)).le h1 L
    have hrpow : ((∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  have hineq_g : (g i) ^ L ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, g j := by
    dsimp only [g]; rw [div_pow, hprod_g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  have hsplit_p : ∏ j ∈ Finset.Ico i stop, g j = g i * ∏ j ∈ Finset.Ico (i + 1) stop, g j := by
    have hset : Finset.Ico i stop = insert i (Finset.Ico (i + 1) stop) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp)]
  have hpow_s : (g i) ^ L = g i * (g i) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rw [hsplit_p, hpow_s] at hineq_g
  have hcancel : (g i) ^ (L - 1) ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico (i + 1) stop, g j :=
    le_of_mul_le_mul_left (by linarith) (hg_pos i hi)
  have hgb : 0 < (gammaBarRatCE114 L : ℝ) := gammaBarRatCE114_pos_real (by omega) hL106
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) stop, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2
  have hlog := Real.log_le_log (pow_pos (hg_pos i hi) (L - 1)) hcancel
  rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' hprod_g_pos.ne',
      Real.log_pow, Real.log_mul (by norm_num) hgb.ne',
      Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2).ne')] at hlog
  have hdi : Real.log (g i) = d i := (hd i hi).symm
  have hdj : ∑ j ∈ Finset.Ico (i + 1) stop, Real.log (g j) = ∑ j ∈ Finset.Ico (i + 1) stop, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat114_spec hL2 hL106
  have h99 := log_10000_div_9529_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat114 L : ℝ) + 809523)) / 16777216 =
    (L : ℝ) * ((lnGbCENat114 L : ℝ) / 16777216 + (809523 : ℝ) / 16777216) by ring]

/-- Log-space dual Cohn–Elkies constraint directly from `DualCleanFP 9529 10000 R (base + start) (base + i + 1)`. -/
theorem log_dual_of_cleanFP {k base start i : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hi_le : base + i + 1 ≤ k) (hsi : start < i)
    (hL2 : 2 ≤ i + 1 - start) (hL106 : i + 1 - start ≤ 114)
    (hclean : DualCleanFP 9529 10000 R (base + start) (base + i + 1))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u ≤ i, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat114 L + 809523) : Nat) : ℝ) / 16777216 := by
  intro L
  have hL_def : L = i + 1 - start := rfl
  let Lmat : Nat → Nat → ℝ := fun r t =>
    if h : r < L ∧ t < L then (gsMuQ R (base + start + r) (base + start + t) (by omega) (by omega) : ℝ) else 0
  let invσ : Fin L → ℝ := fun u => 1 / Real.sqrt (gsSqR R (base + start + (L - 1 - u.val)))
  have hinvσ_pos : ∀ u : Fin L, 0 < invσ u := fun u =>
    div_pos one_pos (Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega)))
  have hinvσ_sq : ∀ u : Fin L, invσ u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
    dsimp only [invσ]; rw [div_pow, one_pow, Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le]
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then invσ u * unitTriInv Lmat (L - 1 - u.val) (L - 1 - t.val) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one]; exact hinvσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular114 (by omega : 1 ≤ L) hL106 M hupper hdiag
  let uInt : Nat → ℤ := fun r => if hr : r < L then v ⟨L - 1 - r, by omega⟩ else 0
  have hnz : ∃ r < base + i + 1 - (base + start), uInt r ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext t
    have h1 := h0 (L - 1 - t.val) (by omega)
    simp only [uInt, show L - 1 - t.val < L by omega, dite_true,
      show L - 1 - (L - 1 - t.val) = t.val by omega] at h1
    exact h1
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
        (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    rw [dualVecOfU_normSq (by omega) hdet]
    refine Finset.sum_bij (fun u _ => L - 1 - u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (by omega)
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro r hr; have hrL := Finset.mem_range.mp hr
      exact ⟨⟨L - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _
      have hinner : ∑ t ∈ Finset.Ici u, M u t * (v t : ℝ) =
          invσ u * fwdSub Lmat (fun r => if r < L then (uInt r : ℝ) else 0) (L - 1 - u.val) := by
        rw [fwdSub_eq_sum_unitTriInv, Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => L - 1 - t.val) ?_ ?_ ?_ ?_
        · intro t ht; have hle := Fin.le_def.mp (Finset.mem_Ici.mp ht)
          exact Finset.mem_range.mpr (by omega)
        · intro t1 _ t2 _ h; exact Fin.ext (by omega)
        · intro j hj; have hjle := Finset.mem_range.mp hj
          exact ⟨⟨L - 1 - j, by omega⟩, Finset.mem_Ici.mpr (Fin.le_def.mpr (by dsimp only; omega)), by dsimp only; omega⟩
        · intro t ht
          have hle : u ≤ t := Finset.mem_Ici.mp ht
          simp only [M, hle, ↓reduceIte, uInt, show L - 1 - t.val < L by omega, dite_true,
            show L - 1 - (L - 1 - t.val) = t.val by omega]
          ring
      rw [hinner, mul_pow, hinvσ_sq u, gsSqR_eq R (by omega), gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      ring
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = 1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
      simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one, hinvσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    have hbij : ∏ u : Fin L, (1 / gsSqR R (base + start + (L - 1 - u.val))) =
        ∏ j ∈ Finset.Ico start (i + 1), (1 / gsSqR R (base + j)) := by
      refine Finset.prod_bij (fun u _ => start + (L - 1 - u.val)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro u1 _ u2 _ h; exact Fin.ext (by omega)
      · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
        exact ⟨⟨L - 1 - (j - start), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro u _; congr 2; omega
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hlhs_eq, hprod_diag] at hv_le
  have hclR : (9529 : ℝ) ≤ (10000 : ℝ) * gsSqR R (base + i) *
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    have hcl := hclean (by omega) hi_le uInt hnz
    have hsubL : base + i + 1 - (base + start) = L := by omega
    have h1 : (gsSqQ R (base + i + 1 - 1) (by omega) : ℝ) = gsSqR R (base + i) := by
      rw [gsSqR_eq R (by omega)]; exact congrArg Rat.cast (gsSqQ_congr (by omega))
    have h2 : ∑ c : Fin k, dualVecOfU R (base + start) (base + i + 1 - (base + start)) (by omega)
          (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) c ^ 2 =
        ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
          (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hu_eq : (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) =
          (fun r => if r < L then (uInt r : ℝ) else 0) := by funext r; simp only [hsubL]
      rw [hu_eq, dualVecOfU_congr_q (h₂ := by omega) hsubL]
    rw [h1, h2] at hcl; exact hcl
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hgsi_pos : 0 < gsSqR R (base + i) := gsSqR_pos R hdet (by omega)
  have hbase_le : ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) ^ L * gsSqR R (base + i) ^ L := by
    have h1 : (9529 / 10000 : ℝ) ≤ gsSqR R (base + i) *
        ((gammaBarRatCE114 L : ℝ) * (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) := by
      have ha : (9529 / 10000 : ℝ) ≤ gsSqR R (base + i) *
          ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
        linarith
      exact ha.trans (mul_le_mul_of_nonneg_left hv_le hgsi_pos.le)
    have hrpow : ((1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos one_pos hprod_pos).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have h2 : (1 : ℝ) ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) * gsSqR R (base + i) *
        (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10000 / 9529)
      linarith
    have hpow := pow_le_pow_left₀ zero_le_one h2 L
    rw [one_pow, mul_pow, mul_pow, hrpow, mul_one_div, le_div_iff₀ hprod_pos] at hpow
    linarith
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u ≤ i, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico start (i + 1), g j =
      (∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hineq_g : ∏ j ∈ Finset.Ico start (i + 1), g j ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) ^ L * (g i) ^ L := by
    dsimp only [g]; rw [hprod_g, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  rw [Finset.prod_Ico_succ_top hsi.le] at hineq_g
  have hpow_s : (g i) ^ L = (g i) ^ (L - 1) * g i := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
  rw [hpow_s] at hineq_g
  have hcancel : ∏ j ∈ Finset.Ico start i, g j ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE114 L : ℝ)) ^ L * (g i) ^ (L - 1) :=
    le_of_mul_le_mul_right (by linarith) (hg_pos i le_rfl)
  have hgb : 0 < (gammaBarRatCE114 L : ℝ) := gammaBarRatCE114_pos_real (by omega) hL106
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico start i, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2.le
  have hlog := Real.log_le_log hprod_g_pos hcancel
  rw [Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2.le).ne'),
      Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' (pow_pos (hg_pos i le_rfl) (L - 1)).ne',
      Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hgb.ne'] at hlog
  have hdi : Real.log (g i) = d i := (hd i le_rfl).symm
  have hdj : ∑ j ∈ Finset.Ico start i, Real.log (g j) = ∑ j ∈ Finset.Ico start i, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2.le).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat114_spec hL2 hL106
  have h99 := log_10000_div_9529_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat114 L : ℝ) + 809523)) / 16777216 =
    (L : ℝ) * ((lnGbCENat114 L : ℝ) / 16777216 + (809523 : ℝ) / 16777216) by ring]

/-- **Direct Primal `SlideDualProfile106` Bridge on `R : Fin k → Fin k → ℤ`**:
connects a clean `P0 + Left/Right Dual-HKZ + Primal Bridge + Tail-Trim` block (and ALL free subblocks
implied by `primalCleanFP_shrink_right` / `dualCleanFP_raise_left`) directly to
`SlideDualProfile106 s β₁ pbCap 6059441 809523` (feeding `fpCertProvider32` / `fpCertProvider64`!). -/
theorem slideDualProfile106_of_cleanFP {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ106 : β₁ ≤ 114) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hP0 : PrimalCleanFP 9529 10000 R base (base + β₁))
    (hPb : PrimalCleanFP 9529 10000 R (base + (β₁ - 1)) (base + min pbCap s))
    (hDual : ∀ i, 2 ≤ i → i < s → DualCleanFP 9529 10000 R (base + if i ≤ β₁ then 1 else β₁) (base + i + 1))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let gsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + u) / gsSqR R base else 1
    SlideDualProfile106 s β₁ pbCap 6059441 809523 (fun u => Real.log (gsRatio u)) := by
  intro gsRatio
  have hc0 : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
  have hgs_pos : ∀ u < s, 0 < gsRatio u := fun u hu => by
    dsimp only [gsRatio]; rw [ite_eq_left hu]; exact div_pos (gsSqR_pos R hdet (by omega)) hc0
  refine ⟨hβ, hβ106, hpb_lo, hpb_hi, hs_lo, hs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
  · intro j hj
    have h1 := hgs_pos j (by omega); have h2 := hgs_pos (j + 1) (by omega)
    have hlovR : gsSqR R (base + j) ≤ (287 / 200 : ℝ) * gsSqR R (base + (j + 1)) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov j hj); simpa using this
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (287 : ℝ) / 200 := by
      rw [div_le_iff₀ h2]; dsimp only [gsRatio]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have h3 := div_le_div_of_nonneg_right hlovR hc0.le
      rw [mul_div_assoc] at h3; exact h3
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_287_div_200_le
  · have hlast := hgs_pos (s - 1) (by omega)
    dsimp only [gsRatio] at hlast ⊢; rw [ite_eq_left (by omega)] at hlast ⊢
    exact Real.log_nonpos hlast.le ((div_le_one hc0).mpr hTrim)
  · intro m hm2 hmβ
    have hP0m : PrimalCleanFP 9529 10000 R base (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hP0
    have h := log_primal_of_cleanFP hdet (base := base) (i := 0) (stop := m)
      (by omega) (by omega) (by omega) (by omega) (by simpa only [Nat.add_zero] using hP0m) hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    have hd0 : Real.log (gsRatio 0) = 0 := by
      dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
    simpa only [Nat.sub_zero, hd0, mul_zero, zero_sub] using h
  · intro m hm1 hm2
    have hPbm : PrimalCleanFP 9529 10000 R (base + (β₁ - 1)) (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hPb
    have h := log_primal_of_cleanFP hdet (base := base) (i := β₁ - 1) (stop := m)
      (by omega) (by omega) (by omega) (by omega) hPbm hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    simpa only [show β₁ - 1 + 1 = β₁ by omega] using h
  · intro ap i hcond
    have hi2 : 2 ≤ i := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have his : i < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if i ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(i ≤ β₁) := by omega
        simp [hgt, h1]
    have hDsub : DualCleanFP 9529 10000 R (base + ap) (base + i + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) (by omega)
        (hDual i hi2 his)
    have hL2 : 2 ≤ i + 1 - ap := by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    have hL106 : i + 1 - ap ≤ 114 := by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
    exact log_dual_of_cleanFP hdet (base := base) (start := ap) (i := i)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) hL2 hL106 hDsub hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])

/-- **Mirror `DualSlide` `SlideDualProfile106` Bridge on `R : Fin k → Fin k → ℤ`**:
under index reversal `u ↦ s - 1 - u`, connects a clean `D0 + Left/Right Primal-HKZ + Dual Bridge +
Dual Tail-Trim` block to THE EXACT SAME `SlideDualProfile106 s β₁ pbCap 6059441 809523`! -/
theorem slideDualProfile106_of_cleanFP_dualSlide {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ106 : β₁ ≤ 114) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hD0 : DualCleanFP 9529 10000 R (base + (s - β₁)) (base + s))
    (hDb : DualCleanFP 9529 10000 R (base + (s - min pbCap s)) (base + (s - β₁) + 1))
    (hPrimal : ∀ u, 2 ≤ u → u < s →
      PrimalCleanFP 9529 10000 R (base + (s - 1 - u)) (base + (s - if u ≤ β₁ then 1 else β₁)))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let dualGsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + (s - 1)) / gsSqR R (base + (s - 1 - u)) else 1
    SlideDualProfile106 s β₁ pbCap 6059441 809523 (fun u => Real.log (dualGsRatio u)) := by
  intro dualGsRatio
  have hcLast : 0 < gsSqR R (base + (s - 1)) := gsSqR_pos R hdet (by omega)
  let dFwd : Nat → ℝ := fun r => if r < s then Real.log (gsSqR R (base + r) / gsSqR R (base + (s - 1))) else 0
  have hd_rev : ∀ u < s, Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := fun u hu => by
    have hpos_u : 0 < gsSqR R (base + (s - 1 - u)) := gsSqR_pos R hdet (by omega)
    dsimp only [dualGsRatio, dFwd]
    rw [ite_eq_left hu, ite_eq_left (by omega), Real.log_div hcLast.ne' hpos_u.ne', Real.log_div hpos_u.ne' hcLast.ne']; ring
  refine ⟨hβ, hβ106, hpb_lo, hpb_hi, hs_lo, hs_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dualGsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.sub_zero, div_self hcLast.ne', Real.log_one]
  · intro j hj
    rw [hd_rev j (by omega), hd_rev (j + 1) (by omega)]
    let p := s - 2 - j
    have hp1 : p + 1 = s - 1 - j := by dsimp [p]; omega
    rw [show s - 1 - (j + 1) = p by dsimp [p]; omega, ← hp1]
    have hp_pos : 0 < gsSqR R (base + p) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hp1_pos : 0 < gsSqR R (base + (p + 1)) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hlovR : gsSqR R (base + p) ≤ (287 / 200 : ℝ) * gsSqR R (base + (p + 1)) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov p (by dsimp [p]; omega)); simpa using this
    dsimp only [dFwd]; rw [ite_eq_left (by dsimp [p]; omega), ite_eq_left (by dsimp [p]; omega),
      Real.log_div hp_pos.ne' hcLast.ne', Real.log_div hp1_pos.ne' hcLast.ne']
    have hdiv : gsSqR R (base + p) / gsSqR R (base + (p + 1)) ≤ 287 / 200 := by
      rw [div_le_iff₀ hp1_pos]; exact hlovR
    have hlog := Real.log_le_log (div_pos hp_pos hp1_pos) hdiv
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hlog
    linarith [hlog.trans log_287_div_200_le]
  · dsimp only [dualGsRatio]; rw [ite_eq_left (by omega), Nat.sub_self, Nat.add_zero]
    have h0_pos : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
    exact Real.log_nonpos (div_pos hcLast h0_pos).le ((div_le_one h0_pos).mpr hTrim)
  · intro m hm2 hmβ
    have hD0m : DualCleanFP 9529 10000 R (base + (s - m)) (base + (s - 1) + 1) := by
      have hsub := dualCleanFP_raise_left (a' := base + (s - m)) hdet (by omega) (by omega) hstop hD0
      simpa only [show base + (s - 1) + 1 = base + s by omega] using hsub
    have hlogD := log_dual_of_cleanFP hdet (base := base) (start := s - m) (i := s - 1)
      (by omega) (by omega) (by omega) (by omega) hD0m hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - 1 + 1 - (s - m) = m := by omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_last0 : dFwd (s - 1) = 0 := by
      dsimp only [dFwd]; rw [ite_eq_left (by omega), div_self hcLast.ne', Real.log_one]
    rw [hd_last0, mul_zero, sub_zero] at hlogD
    have hsum_eq : -(∑ j ∈ Finset.Ico 1 m, Real.log (dualGsRatio j)) = ∑ r ∈ Finset.Ico (s - m) (s - 1), dFwd r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega), neg_neg])
    rwa [hsum_eq]
  · intro m hm1 hm2
    dsimp only []
    let Lb := m - (β₁ - 1)
    have hDbm : DualCleanFP 9529 10000 R (base + (s - m)) (base + (s - β₁) + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by omega) (by omega) hDb
    have hlogD := log_dual_of_cleanFP hdet (base := base) (start := s - m) (i := s - β₁)
      (by omega) (by omega) (by omega) (by omega) hDbm hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - β₁ + 1 - (s - m) = Lb := by dsimp [Lb]; omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_cut : Real.log (dualGsRatio (β₁ - 1)) = -dFwd (s - β₁) := by
      rw [hd_rev (β₁ - 1) (by omega), show s - 1 - (β₁ - 1) = s - β₁ by omega]
    have hsum_eq : (∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j)) = -(∑ r ∈ Finset.Ico (s - m) (s - β₁), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change ((Lb - 1 : Nat) : ℝ) * Real.log (dualGsRatio (β₁ - 1)) - ∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j) ≤
      ((Lb * (lnGbCENat114 Lb + 809523) : Nat) : ℝ) / 16777216
    rw [hd_cut, hsum_eq]; linarith
  · intro ap u hcond
    dsimp only []
    have hu2 : 2 ≤ u := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hus : u < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if u ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(u ≤ β₁) := by omega
        simp [hgt, h1]
    let L := u + 1 - ap
    have hPsub : PrimalCleanFP 9529 10000 R (base + (s - 1 - u)) (base + (s - ap)) :=
      primalCleanFP_shrink_right (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
        (by omega) (by split_ifs <;> omega) (hPrimal u hu2 hus)
    have hlogP := log_primal_of_cleanFP hdet (base := base) (i := s - 1 - u) (stop := s - ap)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega) hPsub hcLast dFwd
      (fun r hr => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - ap - (s - 1 - u) = L := by dsimp [L]; rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    dsimp only [] at hlogP; rw [hL_eq] at hlogP
    have hdu : Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := hd_rev u hus
    have hsum_eq : (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) =
        -(∑ r ∈ Finset.Ico (s - 1 - u + 1) (s - ap), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) - ((L - 1 : Nat) : ℝ) * Real.log (dualGsRatio u) ≤
      ((L * (lnGbCENat114 L + 809523) : Nat) : ℝ) / 16777216
    rw [hdu, hsum_eq]; linarith

/-! ## Section 5: Cohn–Elkies (`d = 1..144`) & Unscaled `SlideDualProfile144Base` Bridges -/

/-- Unscaled log-GSO polytope for `SlideDual-144` (`d 0 = 0`, `β₁ ≤ 144`, `s ≤ 144`, `lnGbCENat144`),
feeding `SlideDualProfile144` after CE-clamp shift `u j = d j + log scale`. -/
structure SlideDualProfile144Base (s β₁ pbCap lllNat slackNat : Nat) (d : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ144 : β₁ ≤ 144
  hpb_lo : β₁ < pbCap
  hpb_hi : pbCap ≤ 2 * β₁ - 1
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hs144 : s ≤ 144
  hd0 : d 0 = 0
  hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (lllNat : ℝ) / 16777216
  htrim : d (s - 1) ≤ 0
  hp0 : ∀ m, 2 ≤ m → m ≤ β₁ →
    -(∑ j ∈ Finset.Ico 1 m, d j) ≤ ((m * (lnGbCENat144 m + slackNat) : Nat) : ℝ) / 16777216
  hpb : ∀ m, β₁ < m → m ≤ min pbCap s →
    let Lb := m - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - (∑ j ∈ Finset.Ico β₁ m, d j) ≤
      ((Lb * (lnGbCENat144 Lb + slackNat) : Nat) : ℝ) / 16777216
  hdual : ∀ ap i, ((1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s)) →
    let L := i + 1 - ap
    (∑ j ∈ Finset.Ico ap i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat144 L + slackNat) : Nat) : ℝ) / 16777216

/-- Log-space primal Cohn–Elkies constraint directly from `PrimalCleanFP 9529 10000` for `L ≤ 144`. -/
theorem log_primal_of_cleanFP144 {k base i stop : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hstop_le : base + stop ≤ k) (hi : i < stop)
    (hL2 : 2 ≤ stop - i) (hL144 : stop - i ≤ 144)
    (hclean : PrimalCleanFP 9529 10000 R (base + i) (base + stop))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u < stop, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := stop - i
    ((L - 1 : Nat) : ℝ) * d i - ∑ j ∈ Finset.Ico (i + 1) stop, d j ≤
      ((L * (lnGbCENat144 L + 809523) : Nat) : ℝ) / 16777216 := by
  intro L
  have hL_def : L = stop - i := rfl
  let σ : Fin L → ℝ := fun u => Real.sqrt (gsSqR R (base + i + u.val))
  have hσ_pos : ∀ u : Fin L, 0 < σ u := fun u => Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega))
  have hσ_sq : ∀ u : Fin L, σ u ^ 2 = gsSqR R (base + i + u.val) := fun u =>
    Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then σ u * (gsMuQ R (base + i + t.val) (base + i + u.val) (by omega) (by omega) : ℝ) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    exact hσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular144 (by omega : 1 ≤ L) hL144 M hupper hdiag
  let z : Nat → ℤ := fun t => if ht : t < L then v ⟨t, ht⟩ else 0
  have hnz : ∃ t < base + stop - (base + i), z t ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext u
    have := h0 u.val (by omega); simpa [z, u.isLt] using this
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    unfold fpProjQForm; push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [u.isLt, dite_true, z]
    have hsplit : Finset.Ici u = insert u (Finset.Ioi u) := by ext t; simp [le_iff_eq_or_lt]
    rw [hsplit, Finset.sum_insert (by simp : u ∉ Finset.Ioi u)]
    have hMu : M u u = σ u := by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one]
    have htail : ∑ t ∈ Finset.Ioi u, M u t * (v t : ℝ) =
        σ u * ∑ t ∈ Finset.Ico (u.val + 1) L,
          if ht : t < L then (v ⟨t, ht⟩ : ℝ) * (gsMuQ R (base + i + t) (base + i + u.val) (by omega) (by omega) : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_Ico.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp ht), t.isLt⟩
      · intro t1 _ t2 _ h; exact Fin.ext h
      · intro t ht
        have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
        exact ⟨⟨t, h2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp only; omega)), rfl⟩
      · intro t ht
        have hle : u ≤ t := le_of_lt (Finset.mem_Ioi.mp ht)
        simp only [M, hle, ↓reduceIte, t.isLt, dite_true]; ring
    rw [hMu, htail, ← mul_add, mul_pow, hσ_sq u, gsSqR_eq R (by omega)]
    push_cast
    refine congrArg (fun s => (gsSqQ R (base + i + u.val) (by omega) : ℝ) * ((v u : ℝ) + s) ^ 2) ?_
    refine Finset.sum_congr rfl fun t ht => by
      have ht2 := (Finset.mem_Ico.mp ht).2
      simp only [ht2, dite_true, Int.cast_mul, Rat.cast_mul, Rat.cast_intCast]
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = gsSqR R (base + i + u.val) := fun u => by
      simp only [M, le_refl, ↓reduceIte, gsMuQ_self_fp R hdet (base + i + u.val) (by omega), Rat.cast_one, mul_one, hσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    refine Finset.prod_bij (fun u _ => i + u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
      exact ⟨⟨j - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _; congr 1; omega
  have hclR : (9529 : ℝ) * gsSqR R (base + i) ≤ (10000 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by
    have hcl := hclean (by omega) hstop_le z hnz
    have hsub : base + stop - (base + i) = L := by omega
    rw [fpProjQForm_congr_q (h₂ := by omega) hsub] at hcl
    rw [gsSqR_eq R (by omega)]
    exact_mod_cast hcl
  rw [hlhs_eq, hprod_diag] at hv_le
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u < stop, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico i stop, g j = (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hbase_le : gsSqR R (base + i) ^ L ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
    have h1 : gsSqR R (base + i) ≤
        ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) *
          (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have ha : gsSqR R (base + i) ≤ (10000 / 9529 : ℝ) * (fpProjQForm R (base + i) L (by omega) z : ℝ) := by linarith
      calc _ ≤ (10000 / 9529 : ℝ) * ((gammaBarRatCE144 L : ℝ) *
            (∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) :=
          ha.trans (mul_le_mul_of_nonneg_left hv_le (by norm_num))
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (gsSqR_pos R hdet (by omega)).le h1 L
    have hrpow : ((∏ j ∈ Finset.Ico i stop, gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        ∏ j ∈ Finset.Ico i stop, gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rwa [mul_pow, hrpow] at hpow
  have hineq_g : (g i) ^ L ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico i stop, g j := by
    dsimp only [g]; rw [div_pow, hprod_g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  have hsplit_p : ∏ j ∈ Finset.Ico i stop, g j = g i * ∏ j ∈ Finset.Ico (i + 1) stop, g j := by
    have hset : Finset.Ico i stop = insert i (Finset.Ico (i + 1) stop) := by ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hset, Finset.prod_insert (by simp)]
  have hpow_s : (g i) ^ L = g i * (g i) ^ (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
  rw [hsplit_p, hpow_s] at hineq_g
  have hcancel : (g i) ^ (L - 1) ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) ^ L * ∏ j ∈ Finset.Ico (i + 1) stop, g j :=
    le_of_mul_le_mul_left (by linarith) (hg_pos i hi)
  have hgb : 0 < (gammaBarRatCE144 L : ℝ) := gammaBarRatCE144_pos_real (by omega) hL144
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico (i + 1) stop, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2
  have hlog := Real.log_le_log (pow_pos (hg_pos i hi) (L - 1)) hcancel
  rw [Real.log_pow, Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' hprod_g_pos.ne',
      Real.log_pow, Real.log_mul (by norm_num) hgb.ne',
      Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2).ne')] at hlog
  have hdi : Real.log (g i) = d i := (hd i hi).symm
  have hdj : ∑ j ∈ Finset.Ico (i + 1) stop, Real.log (g j) = ∑ j ∈ Finset.Ico (i + 1) stop, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat144_spec hL2 hL144
  have h99 := log_10000_div_9529_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat144 L : ℝ) + 809523)) / 16777216 =
    (L : ℝ) * ((lnGbCENat144 L : ℝ) / 16777216 + (809523 : ℝ) / 16777216) by ring]

/-- Log-space dual Cohn–Elkies constraint directly from `DualCleanFP 9529 10000` for `L ≤ 144`. -/
theorem log_dual_of_cleanFP144 {k base start i : Nat} {R : Fin k → Fin k → ℤ}
    (hdet : (Matrix.of R).det ≠ 0) (hi_le : base + i + 1 ≤ k) (hsi : start < i)
    (hL2 : 2 ≤ i + 1 - start) (hL144 : i + 1 - start ≤ 144)
    (hclean : DualCleanFP 9529 10000 R (base + start) (base + i + 1))
    {c0 : ℝ} (hc0 : 0 < c0)
    (d : Nat → ℝ) (hd : ∀ u ≤ i, d u = Real.log (gsSqR R (base + u) / c0)) :
    let L := i + 1 - start
    (∑ j ∈ Finset.Ico start i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat144 L + 809523) : Nat) : ℝ) / 16777216 := by
  intro L
  have hL_def : L = i + 1 - start := rfl
  let Lmat : Nat → Nat → ℝ := fun r t =>
    if h : r < L ∧ t < L then (gsMuQ R (base + start + r) (base + start + t) (by omega) (by omega) : ℝ) else 0
  let invσ : Fin L → ℝ := fun u => 1 / Real.sqrt (gsSqR R (base + start + (L - 1 - u.val)))
  have hinvσ_pos : ∀ u : Fin L, 0 < invσ u := fun u =>
    div_pos one_pos (Real.sqrt_pos.mpr (gsSqR_pos R hdet (by omega)))
  have hinvσ_sq : ∀ u : Fin L, invσ u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
    dsimp only [invσ]; rw [div_pow, one_pow, Real.sq_sqrt (gsSqR_pos R hdet (by omega)).le]
  let M : Matrix (Fin L) (Fin L) ℝ := fun u t =>
    if u ≤ t then invσ u * unitTriInv Lmat (L - 1 - u.val) (L - 1 - t.val) else 0
  have hupper : M.IsUpperTriangular := by
    intro u t htu; dsimp only [id] at htu; simp [M, not_le.mpr htu]
  have hdiag : ∀ u : Fin L, 0 < M u u := fun u => by
    simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one]; exact hinvσ_pos u
  obtain ⟨v, hv_ne, hv_le⟩ := ce_upperTriangular144 (by omega : 1 ≤ L) hL144 M hupper hdiag
  let uInt : Nat → ℤ := fun r => if hr : r < L then v ⟨L - 1 - r, by omega⟩ else 0
  have hnz : ∃ r < base + i + 1 - (base + start), uInt r ≠ 0 := by
    by_contra h0; push Not at h0; apply hv_ne; funext t
    have h1 := h0 (L - 1 - t.val) (by omega)
    simp only [uInt, show L - 1 - t.val < L by omega, dite_true,
      show L - 1 - (L - 1 - t.val) = t.val by omega] at h1
    exact h1
  have hlhs_eq : ∑ u : Fin L, (∑ t ∈ Finset.Ici u, M u t * (v t : ℝ)) ^ 2 =
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
        (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    rw [dualVecOfU_normSq (by omega) hdet]
    refine Finset.sum_bij (fun u _ => L - 1 - u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (by omega)
    · intro u1 _ u2 _ h; exact Fin.ext (by omega)
    · intro r hr; have hrL := Finset.mem_range.mp hr
      exact ⟨⟨L - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro u _
      have hinner : ∑ t ∈ Finset.Ici u, M u t * (v t : ℝ) =
          invσ u * fwdSub Lmat (fun r => if r < L then (uInt r : ℝ) else 0) (L - 1 - u.val) := by
        rw [fwdSub_eq_sum_unitTriInv, Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => L - 1 - t.val) ?_ ?_ ?_ ?_
        · intro t ht; have hle := Fin.le_def.mp (Finset.mem_Ici.mp ht)
          exact Finset.mem_range.mpr (by omega)
        · intro t1 _ t2 _ h; exact Fin.ext (by omega)
        · intro j hj; have hjle := Finset.mem_range.mp hj
          exact ⟨⟨L - 1 - j, by omega⟩, Finset.mem_Ici.mpr (Fin.le_def.mpr (by dsimp only; omega)), by dsimp only; omega⟩
        · intro t ht
          have hle : u ≤ t := Finset.mem_Ici.mp ht
          simp only [M, hle, ↓reduceIte, uInt, show L - 1 - t.val < L by omega, dite_true,
            show L - 1 - (L - 1 - t.val) = t.val by omega]
          ring
      rw [hinner, mul_pow, hinvσ_sq u, gsSqR_eq R (by omega), gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      ring
  have hprod_diag : ∏ u : Fin L, M u u ^ 2 = 1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
    have h1 : ∀ u : Fin L, M u u ^ 2 = 1 / gsSqR R (base + start + (L - 1 - u.val)) := fun u => by
      simp only [M, le_refl, ↓reduceIte, unitTriInv_self, mul_one, hinvσ_sq u]
    rw [Finset.prod_congr rfl (fun u _ => h1 u)]
    have hbij : ∏ u : Fin L, (1 / gsSqR R (base + start + (L - 1 - u.val))) =
        ∏ j ∈ Finset.Ico start (i + 1), (1 / gsSqR R (base + j)) := by
      refine Finset.prod_bij (fun u _ => start + (L - 1 - u.val)) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro u1 _ u2 _ h; exact Fin.ext (by omega)
      · intro j hj; have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
        exact ⟨⟨L - 1 - (j - start), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro u _; congr 2; omega
    rw [hbij, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [hlhs_eq, hprod_diag] at hv_le
  have hclR : (9529 : ℝ) ≤ (10000 : ℝ) * gsSqR R (base + i) *
      ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
    have hcl := hclean (by omega) hi_le uInt hnz
    have hsubL : base + i + 1 - (base + start) = L := by omega
    have h1 : (gsSqQ R (base + i + 1 - 1) (by omega) : ℝ) = gsSqR R (base + i) := by
      rw [gsSqR_eq R (by omega)]; exact congrArg Rat.cast (gsSqQ_congr (by omega))
    have h2 : ∑ c : Fin k, dualVecOfU R (base + start) (base + i + 1 - (base + start)) (by omega)
          (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) c ^ 2 =
        ∑ c : Fin k, dualVecOfU R (base + start) L (by omega)
          (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hu_eq : (fun r => if r < base + i + 1 - (base + start) then (uInt r : ℝ) else 0) =
          (fun r => if r < L then (uInt r : ℝ) else 0) := by funext r; simp only [hsubL]
      rw [hu_eq, dualVecOfU_congr_q (h₂ := by omega) hsubL]
    rw [h1, h2] at hcl; exact hcl
  have hprod_pos : 0 < ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) :=
    Finset.prod_pos fun j hj => gsSqR_pos R hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hgsi_pos : 0 < gsSqR R (base + i) := gsSqR_pos R hdet (by omega)
  have hbase_le : ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) ^ L * gsSqR R (base + i) ^ L := by
    have h1 : (9529 / 10000 : ℝ) ≤ gsSqR R (base + i) *
        ((gammaBarRatCE144 L : ℝ) * (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) := by
      have ha : (9529 / 10000 : ℝ) ≤ gsSqR R (base + i) *
          ∑ c : Fin k, dualVecOfU R (base + start) L (by omega) (fun r => if r < L then (uInt r : ℝ) else 0) c ^ 2 := by
        linarith
      exact ha.trans (mul_le_mul_of_nonneg_left hv_le hgsi_pos.le)
    have hrpow : ((1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ))) ^ L =
        1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos one_pos hprod_pos).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have h2 : (1 : ℝ) ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) * gsSqR R (base + i) *
        (1 / ∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) ^ ((1 : ℝ) / (L : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10000 / 9529)
      linarith
    have hpow := pow_le_pow_left₀ zero_le_one h2 L
    rw [one_pow, mul_pow, mul_pow, hrpow, mul_one_div, le_div_iff₀ hprod_pos] at hpow
    linarith
  let g : Nat → ℝ := fun u => gsSqR R (base + u) / c0
  have hg_pos : ∀ u ≤ i, 0 < g u := fun u hu => div_pos (gsSqR_pos R hdet (by omega)) hc0
  have hprod_g : ∏ j ∈ Finset.Ico start (i + 1), g j =
      (∏ j ∈ Finset.Ico start (i + 1), gsSqR R (base + j)) / c0 ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
  have hineq_g : ∏ j ∈ Finset.Ico start (i + 1), g j ≤
      ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) ^ L * (g i) ^ L := by
    dsimp only [g]; rw [hprod_g, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase_le (pow_nonneg hc0.le L)
  rw [Finset.prod_Ico_succ_top hsi.le] at hineq_g
  have hpow_s : (g i) ^ L = (g i) ^ (L - 1) * g i := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
  rw [hpow_s] at hineq_g
  have hcancel : ∏ j ∈ Finset.Ico start i, g j ≤ ((10000 / 9529 : ℝ) * (gammaBarRatCE144 L : ℝ)) ^ L * (g i) ^ (L - 1) :=
    le_of_mul_le_mul_right (by linarith) (hg_pos i le_rfl)
  have hgb : 0 < (gammaBarRatCE144 L : ℝ) := gammaBarRatCE144_pos_real (by omega) hL144
  have hprod_g_pos : 0 < ∏ j ∈ Finset.Ico start i, g j := Finset.prod_pos fun j hj => hg_pos j (Finset.mem_Ico.mp hj).2.le
  have hlog := Real.log_le_log hprod_g_pos hcancel
  rw [Real.log_prod (fun j hj => (hg_pos j (Finset.mem_Ico.mp hj).2.le).ne'),
      Real.log_mul (pow_pos (mul_pos (by norm_num) hgb) L).ne' (pow_pos (hg_pos i le_rfl) (L - 1)).ne',
      Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hgb.ne'] at hlog
  have hdi : Real.log (g i) = d i := (hd i le_rfl).symm
  have hdj : ∑ j ∈ Finset.Ico start i, Real.log (g j) = ∑ j ∈ Finset.Ico start i, d j :=
    Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_Ico.mp hj).2.le).symm
  rw [hdi, hdj] at hlog
  have hln := lnGbCENat144_spec hL2 hL144
  have h99 := log_10000_div_9529_le
  push_cast
  nlinarith [show ((L : ℝ) * ((lnGbCENat144 L : ℝ) + 809523)) / 16777216 =
    (L : ℝ) * ((lnGbCENat144 L : ℝ) / 16777216 + (809523 : ℝ) / 16777216) by ring]

/-- **Direct Primal `SlideDualProfile144Base` Bridge (`β₁ ≤ 144`, `s ≤ 144`)**. -/
theorem slideDualProfile144Base_of_cleanFP {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ144 : β₁ ≤ 144) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hs144 : s ≤ 144) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hP0 : PrimalCleanFP 9529 10000 R base (base + β₁))
    (hPb : PrimalCleanFP 9529 10000 R (base + (β₁ - 1)) (base + min pbCap s))
    (hDual : ∀ i, 2 ≤ i → i < s → DualCleanFP 9529 10000 R (base + if i ≤ β₁ then 1 else β₁) (base + i + 1))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let gsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + u) / gsSqR R base else 1
    SlideDualProfile144Base s β₁ pbCap 6059441 809523 (fun u => Real.log (gsRatio u)) := by
  intro gsRatio
  have hc0 : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
  have hgs_pos : ∀ u < s, 0 < gsRatio u := fun u hu => by
    dsimp only [gsRatio]; rw [ite_eq_left hu]; exact div_pos (gsSqR_pos R hdet (by omega)) hc0
  refine ⟨hβ, hβ144, hpb_lo, hpb_hi, hs_lo, hs_hi, hs144, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
  · intro j hj
    have h1 := hgs_pos j (by omega); have h2 := hgs_pos (j + 1) (by omega)
    have hlovR : gsSqR R (base + j) ≤ (287 / 200 : ℝ) * gsSqR R (base + (j + 1)) := by
      rw [gsSqR_eq R (by omega), gsSqR_eq R (by omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov j hj); simpa using this
    have hdiv : gsRatio j / gsRatio (j + 1) ≤ (287 : ℝ) / 200 := by
      rw [div_le_iff₀ h2]; dsimp only [gsRatio]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      have h3 := div_le_div_of_nonneg_right hlovR hc0.le
      rw [mul_div_assoc] at h3; exact h3
    have hlog := Real.log_le_log (div_pos h1 h2) hdiv
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    exact hlog.trans log_287_div_200_le
  · have hlast := hgs_pos (s - 1) (by omega)
    dsimp only [gsRatio] at hlast ⊢; rw [ite_eq_left (by omega)] at hlast ⊢
    exact Real.log_nonpos hlast.le ((div_le_one hc0).mpr hTrim)
  · intro m hm2 hmβ
    have hP0m : PrimalCleanFP 9529 10000 R base (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hP0
    have h := log_primal_of_cleanFP144 hdet (base := base) (i := 0) (stop := m)
      (by omega) (by omega) (by omega) (by omega) (by simpa only [Nat.add_zero] using hP0m) hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    have hd0 : Real.log (gsRatio 0) = 0 := by
      dsimp only [gsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.add_zero, div_self hc0.ne', Real.log_one]
    simpa only [Nat.sub_zero, hd0, mul_zero, zero_sub] using h
  · intro m hm1 hm2
    have hPbm : PrimalCleanFP 9529 10000 R (base + (β₁ - 1)) (base + m) :=
      primalCleanFP_shrink_right (by omega) (by omega) (by omega) hPb
    have h := log_primal_of_cleanFP144 hdet (base := base) (i := β₁ - 1) (stop := m)
      (by omega) (by omega) (by omega) (by omega) hPbm hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])
    simpa only [show β₁ - 1 + 1 = β₁ by omega] using h
  · intro ap i hcond
    have hi2 : 2 ≤ i := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have his : i < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if i ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(i ≤ β₁) := by omega
        simp [hgt, h1]
    have hDsub : DualCleanFP 9529 10000 R (base + ap) (base + i + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) (by omega)
        (hDual i hi2 his)
    have hL2 : 2 ≤ i + 1 - ap := by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    have hL144 : i + 1 - ap ≤ 144 := by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
    exact log_dual_of_cleanFP144 hdet (base := base) (start := ap) (i := i)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega) hL2 hL144 hDsub hc0
      (fun u => Real.log (gsRatio u)) (fun u hu => by dsimp only [gsRatio]; rw [ite_eq_left (by omega)])

/-- **Mirror `DualSlide` `SlideDualProfile144Base` Bridge (`β₁ ≤ 144`, `s ≤ 144`)**. -/
theorem slideDualProfile144Base_of_cleanFP_dualSlide {k : Nat} (R : Fin k → Fin k → ℤ) (hdet : (Matrix.of R).det ≠ 0)
    (base s β₁ pbCap : Nat) (hβ : 2 ≤ β₁) (hβ144 : β₁ ≤ 144) (hpb_lo : β₁ < pbCap) (hpb_hi : pbCap ≤ 2 * β₁ - 1)
    (hs_lo : β₁ < s) (hs_hi : s ≤ 2 * β₁) (hs144 : s ≤ 144) (hstop : base + s ≤ k)
    (hlov : ∀ j (hj : j < s - 1), gsSqQ R (base + j) (by omega) ≤ (287 / 200 : ℚ) * gsSqQ R (base + (j + 1)) (by omega))
    (hD0 : DualCleanFP 9529 10000 R (base + (s - β₁)) (base + s))
    (hDb : DualCleanFP 9529 10000 R (base + (s - min pbCap s)) (base + (s - β₁) + 1))
    (hPrimal : ∀ u, 2 ≤ u → u < s →
      PrimalCleanFP 9529 10000 R (base + (s - 1 - u)) (base + (s - if u ≤ β₁ then 1 else β₁)))
    (hTrim : gsSqR R (base + (s - 1)) ≤ gsSqR R base) :
    let dualGsRatio : Nat → ℝ := fun u => if u < s then gsSqR R (base + (s - 1)) / gsSqR R (base + (s - 1 - u)) else 1
    SlideDualProfile144Base s β₁ pbCap 6059441 809523 (fun u => Real.log (dualGsRatio u)) := by
  intro dualGsRatio
  have hcLast : 0 < gsSqR R (base + (s - 1)) := gsSqR_pos R hdet (by omega)
  let dFwd : Nat → ℝ := fun r => if r < s then Real.log (gsSqR R (base + r) / gsSqR R (base + (s - 1))) else 0
  have hd_rev : ∀ u < s, Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := fun u hu => by
    have hpos_u : 0 < gsSqR R (base + (s - 1 - u)) := gsSqR_pos R hdet (by omega)
    dsimp only [dualGsRatio, dFwd]
    rw [ite_eq_left hu, ite_eq_left (by omega), Real.log_div hcLast.ne' hpos_u.ne', Real.log_div hpos_u.ne' hcLast.ne']; ring
  refine ⟨hβ, hβ144, hpb_lo, hpb_hi, hs_lo, hs_hi, hs144, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [dualGsRatio]; rw [ite_eq_left (by omega : 0 < s), Nat.sub_zero, div_self hcLast.ne', Real.log_one]
  · intro j hj
    rw [hd_rev j (by omega), hd_rev (j + 1) (by omega)]
    let p := s - 2 - j
    have hp1 : p + 1 = s - 1 - j := by dsimp [p]; omega
    rw [show s - 1 - (j + 1) = p by dsimp [p]; omega, ← hp1]
    have hp_pos : 0 < gsSqR R (base + p) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hp1_pos : 0 < gsSqR R (base + (p + 1)) := gsSqR_pos R hdet (by dsimp [p]; omega)
    have hlovR : gsSqR R (base + p) ≤ (287 / 200 : ℝ) * gsSqR R (base + (p + 1)) := by
      rw [gsSqR_eq R (by dsimp [p]; omega), gsSqR_eq R (by dsimp [p]; omega)]
      have := (Rat.cast_le (K := ℝ)).mpr (hlov p (by dsimp [p]; omega)); simpa using this
    dsimp only [dFwd]; rw [ite_eq_left (by dsimp [p]; omega), ite_eq_left (by dsimp [p]; omega),
      Real.log_div hp_pos.ne' hcLast.ne', Real.log_div hp1_pos.ne' hcLast.ne']
    have hdiv : gsSqR R (base + p) / gsSqR R (base + (p + 1)) ≤ 287 / 200 := by
      rw [div_le_iff₀ hp1_pos]; exact hlovR
    have hlog := Real.log_le_log (div_pos hp_pos hp1_pos) hdiv
    rw [Real.log_div hp_pos.ne' hp1_pos.ne'] at hlog
    linarith [hlog.trans log_287_div_200_le]
  · dsimp only [dualGsRatio]; rw [ite_eq_left (by omega), Nat.sub_self, Nat.add_zero]
    have h0_pos : 0 < gsSqR R base := gsSqR_pos R hdet (by omega)
    exact Real.log_nonpos (div_pos hcLast h0_pos).le ((div_le_one h0_pos).mpr hTrim)
  · intro m hm2 hmβ
    have hD0m : DualCleanFP 9529 10000 R (base + (s - m)) (base + (s - 1) + 1) := by
      have hsub := dualCleanFP_raise_left (a' := base + (s - m)) hdet (by omega) (by omega) hstop hD0
      simpa only [show base + (s - 1) + 1 = base + s by omega] using hsub
    have hlogD := log_dual_of_cleanFP144 hdet (base := base) (start := s - m) (i := s - 1)
      (by omega) (by omega) (by omega) (by omega) hD0m hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - 1 + 1 - (s - m) = m := by omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_last0 : dFwd (s - 1) = 0 := by
      dsimp only [dFwd]; rw [ite_eq_left (by omega), div_self hcLast.ne', Real.log_one]
    rw [hd_last0, mul_zero, sub_zero] at hlogD
    have hsum_eq : -(∑ j ∈ Finset.Ico 1 m, Real.log (dualGsRatio j)) = ∑ r ∈ Finset.Ico (s - m) (s - 1), dFwd r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega), neg_neg])
    rwa [hsum_eq]
  · intro m hm1 hm2
    dsimp only []
    let Lb := m - (β₁ - 1)
    have hDbm : DualCleanFP 9529 10000 R (base + (s - m)) (base + (s - β₁) + 1) :=
      dualCleanFP_raise_left hdet (by omega) (by omega) (by omega) hDb
    have hlogD := log_dual_of_cleanFP144 hdet (base := base) (start := s - m) (i := s - β₁)
      (by omega) (by omega) (by omega) (by omega) hDbm hcLast dFwd
      (fun u hu => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - β₁ + 1 - (s - m) = Lb := by dsimp [Lb]; omega
    dsimp only [] at hlogD; rw [hL_eq] at hlogD
    have hd_cut : Real.log (dualGsRatio (β₁ - 1)) = -dFwd (s - β₁) := by
      rw [hd_rev (β₁ - 1) (by omega), show s - 1 - (β₁ - 1) = s - β₁ by omega]
    have hsum_eq : (∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j)) = -(∑ r ∈ Finset.Ico (s - m) (s - β₁), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change ((Lb - 1 : Nat) : ℝ) * Real.log (dualGsRatio (β₁ - 1)) - ∑ j ∈ Finset.Ico β₁ m, Real.log (dualGsRatio j) ≤
      ((Lb * (lnGbCENat144 Lb + 809523) : Nat) : ℝ) / 16777216
    rw [hd_cut, hsum_eq]; linarith
  · intro ap u hcond
    dsimp only []
    have hu2 : 2 ≤ u := by rcases hcond with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have hus : u < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
    have hstart_le : (if u ≤ β₁ then 1 else β₁) ≤ ap := by
      rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · simp [h3, h1]
      · have hgt : ¬(u ≤ β₁) := by omega
        simp [hgt, h1]
    let L := u + 1 - ap
    have hPsub : PrimalCleanFP 9529 10000 R (base + (s - 1 - u)) (base + (s - ap)) :=
      primalCleanFP_shrink_right (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
        (by omega) (by split_ifs <;> omega) (hPrimal u hu2 hus)
    have hlogP := log_primal_of_cleanFP144 hdet (base := base) (i := s - 1 - u) (stop := s - ap)
      (by omega) (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega)
      (by rcases hcond with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega) hPsub hcLast dFwd
      (fun r hr => by dsimp only [dFwd]; rw [ite_eq_left (by omega)])
    have hL_eq : s - ap - (s - 1 - u) = L := by dsimp [L]; rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
    dsimp only [] at hlogP; rw [hL_eq] at hlogP
    have hdu : Real.log (dualGsRatio u) = -dFwd (s - 1 - u) := hd_rev u hus
    have hsum_eq : (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) =
        -(∑ r ∈ Finset.Ico (s - 1 - u + 1) (s - ap), dFwd r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
        (fun x hx y hy h => by simp only [Finset.mem_Ico] at hx hy; omega)
        (fun r hr => ⟨s - 1 - r, by simp only [Finset.mem_Ico] at hr ⊢; omega, by simp only [Finset.mem_Ico] at hr; omega⟩)
        (fun j hj => by rw [hd_rev j (by have := (Finset.mem_Ico.mp hj).2; omega)])
    change (∑ j ∈ Finset.Ico ap u, Real.log (dualGsRatio j)) - ((L - 1 : Nat) : ℝ) * Real.log (dualGsRatio u) ≤
      ((L * (lnGbCENat144 L + 809523) : Nat) : ℝ) / 16777216
    rw [hdu, hsum_eq]; linarith

end HermiteSVP.Gen.FPSlideDualBarrier
