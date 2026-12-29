import Submission.Tower.FullStep0S8Top

/-!
# Block-Localized `fpLLLRange` via Tail-Scaling (`FullStep0BlockLLL`)

Provides `bStarProj`, `gsSqProjQ`, `InBlockSpan`, and **`fpLLLRange_s8_step0_block`**:
wraps `fpLLLRange_s8_step0` with `m := hi` and a tail-scaled basis `B_sc` (`2^{211} ≤ gsSqQ B_sc r ≤ 2^{213}`
for `r ≥ hi`) so that `hL_min` ONLY needs to hold for vectors `v` strictly inside `InBlockSpan B_init lo hi v`
(never involving rows `≥ hi`)!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open HermiteSVP.AnthropicLattice.FPDBKZ
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 1: Orthogonal Projection `gsSqProjQ` & `InBlockSpan`
-- =====================================================================

/-- Orthogonal projection of an integer vector `v` modulo `span(B[0 .. lo - 1])`. -/
noncomputable def bStarProj {k : Nat} (B : Fin k → Fin k → Int) (lo : Nat) (hlo : lo ≤ k)
    (v : Fin k → Int) : Fin k → ℚ :=
  fun col => (v col : ℚ) -
    ∑ u : Fin lo, (gsDot (fun c => (v c : ℚ)) (bStar B u.val (by omega)) / gsSqQ B u.val (by omega)) *
      bStar B u.val (by omega) col

/-- Squared Euclidean norm of the orthogonal projection of `v` modulo `span(B[0 .. lo - 1])`. -/
noncomputable def gsSqProjQ {k : Nat} (B : Fin k → Fin k → Int) (lo : Nat) (hlo : lo ≤ k)
    (v : Fin k → Int) : ℚ :=
  gsDot (bStarProj B lo hlo v) (bStarProj B lo hlo v)

/-- `v` is an integer linear combination of `B[0 .. hi - 1]` with some nonzero coefficient in `[lo, hi)`. -/
def InBlockSpan {k : Nat} (B : Fin k → Fin k → Int) (lo hi : Nat) (v : Fin k → Int) : Prop :=
  ∃ c : Fin k → Int, (∀ j : Fin k, hi ≤ j.val → c j = 0) ∧
    (∃ j : Fin k, lo ≤ j.val ∧ j.val < hi ∧ c j ≠ 0) ∧
    ∀ col : Fin k, v col = ∑ j : Fin k, c j * B j col

theorem inBlockSpan_mono_hi {k lo hi1 hi2 : Nat} {B : Fin k → Fin k → Int} {v : Fin k → Int}
    (h12 : hi1 ≤ hi2) (hv : InBlockSpan B lo hi1 v) : InBlockSpan B lo hi2 v := by
  obtain ⟨c, h0, ⟨j, hj1, hj2, hcj⟩, hsum⟩ := hv
  exact ⟨c, fun u hu => h0 u (by omega), ⟨j, hj1, by omega, hcj⟩, hsum⟩

theorem inBlockSpan_self {k lo hi : Nat} (B : Fin k → Fin k → Int) (hlo : lo < hi) (hhi : hi ≤ k) :
    InBlockSpan B lo hi (B ⟨lo, by omega⟩) :=
  ⟨fun j => if j.val = lo then 1 else 0, fun j hj => by dsimp only; rw [if_neg (by omega)],
   ⟨⟨lo, by omega⟩, le_rfl, hlo, by simp only [↓reduceIte]; decide⟩,
   fun col => by
     rw [Finset.sum_eq_single (⟨lo, by omega⟩ : Fin k)
       (fun j _ hj => by dsimp only; rw [if_neg (fun h => hj (Fin.ext h)), zero_mul])
       (fun h => absurd (Finset.mem_univ _) h)]
     simp only [↓reduceIte, one_mul]⟩

theorem gsSqProjQ_eq_of_prefix {k lo : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlo : lo ≤ k) (hfix : ∀ i (hi : i < k), i < lo → B2 ⟨i, hi⟩ = B1 ⟨i, hi⟩) (v : Fin k → Int) :
    gsSqProjQ B2 lo hlo v = gsSqProjQ B1 lo hlo v := by
  have hb : ∀ u (hu : u < lo), bStar B2 u (by omega) = bStar B1 u (by omega) := by
    intro u; induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro hu; funext col; rw [bStar, bStar]; dsimp only
      rw [congrFun (hfix u (by omega) hu) col]; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hr : (fun c => (B2 ⟨u, by omega⟩ c : ℚ)) = fun c => (B1 ⟨u, by omega⟩ c : ℚ) :=
        funext fun c => by rw [congrFun (hfix u (by omega) hu) c]
      rw [ihu t.val t.isLt (by omega), hr]
  have hp : bStarProj B2 lo hlo v = bStarProj B1 lo hlo v := by
    funext col; unfold bStarProj; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hbu := hb u.val u.isLt
    unfold gsSqQ; rw [hbu]
  unfold gsSqProjQ; rw [hp]

theorem gsSqProjQ_eq_gsSqQ_of_prefix {k lo : Nat} {B B' : Fin k → Fin k → Int}
    (hlo : lo < k) (hfix : ∀ i (hi : i < k), i < lo → B' ⟨i, hi⟩ = B ⟨i, hi⟩) :
    gsSqQ B' lo hlo = gsSqProjQ B lo hlo.le (B' ⟨lo, hlo⟩) := by
  rw [← gsSqProjQ_eq_of_prefix hlo.le hfix]
  unfold gsSqQ gsSqProjQ bStarProj
  have hb : bStar B' lo hlo = fun col => (B' ⟨lo, hlo⟩ col : ℚ) -
      ∑ u : Fin lo, (gsDot (fun c => (B' ⟨lo, hlo⟩ c : ℚ)) (bStar B' u.val (by omega)) /
        gsSqQ B' u.val (by omega)) * bStar B' u.val (by omega) col := by
    funext col; rw [bStar]; rfl
  rw [hb]

theorem gsSqProjQ_self {k lo : Nat} (B : Fin k → Fin k → Int) (hlo : lo < k) :
    gsSqProjQ B lo hlo.le (B ⟨lo, hlo⟩) = gsSqQ B lo hlo :=
  (gsSqProjQ_eq_gsSqQ_of_prefix hlo fun _ _ _ => rfl).symm

theorem gsSqProjQ_nonneg {k lo : Nat} (B : Fin k → Fin k → Int) (hlo : lo ≤ k) (v : Fin k → Int) :
    0 ≤ gsSqProjQ B lo hlo v := by
  unfold gsSqProjQ gsDot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem bStarProj_orth {k lo : Nat} {B : Fin k → Fin k → Int} (hdet : (Matrix.of B).det ≠ 0)
    (hlo : lo ≤ k) (v : Fin k → Int) (u : Fin lo) :
    gsDot (bStarProj B lo hlo v) (bStar B u.val (by omega)) = 0 := by
  conv_lhs => unfold gsDot bStarProj
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
  have hterm : ∀ t : Fin lo,
      ∑ col : Fin k, (gsDot (fun c => (v c : ℚ)) (bStar B t.val (by omega)) / gsSqQ B t.val (by omega)) *
        bStar B t.val (by omega) col * bStar B u.val (by omega) col =
      if t = u then gsDot (fun c => (v c : ℚ)) (bStar B u.val (by omega)) else 0 := fun t => by
    have hmul : ∑ col : Fin k, (gsDot (fun c => (v c : ℚ)) (bStar B t.val (by omega)) / gsSqQ B t.val (by omega)) *
        bStar B t.val (by omega) col * bStar B u.val (by omega) col =
        (gsDot (fun c => (v c : ℚ)) (bStar B t.val (by omega)) / gsSqQ B t.val (by omega)) *
        gsDot (bStar B t.val (by omega)) (bStar B u.val (by omega)) := by
      unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
    rw [hmul]
    by_cases htu : t = u
    · subst htu; rw [ite_eq_left rfl]
      exact div_mul_cancel₀ _ (bStar_props B hdet t.val (by omega)).2.1.ne'
    · rw [ite_eq_right htu]
      have horth : gsDot (bStar B t.val (by omega)) (bStar B u.val (by omega)) = 0 := by
        rcases lt_or_gt_of_ne (fun h => htu (Fin.ext h)) with hlt | hgt
        · rw [gsDot_comm]; exact (bStar_props B hdet u.val (by omega)).1 t.val hlt
        · exact (bStar_props B hdet t.val (by omega)).1 u.val hgt
      rw [horth, mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold gsDot; exact sub_self _

/-- For `v = ∑ j, c j * B j` with max nonzero index `u ≥ lo`, `gsSqProjQ B lo v ≥ gsSqQ B u`. -/
theorem gsSqProjQ_ge_gsSqQ_max {k lo : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hlo : lo ≤ k) {v : Fin k → Int} {c : Fin k → Int}
    (hv : ∀ col : Fin k, v col = ∑ j : Fin k, c j * B j col)
    {u : Fin k} (hu_lo : lo ≤ u.val) (hcu : c u ≠ 0) (hmax : ∀ j : Fin k, u.val < j.val → c j = 0) :
    gsSqQ B u.val u.isLt ≤ gsSqProjQ B lo hlo v := by
  have hdot_u : gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) = (c u : ℚ) * gsSqQ B u.val u.isLt := by
    have hv_dot : gsDot (fun col => (v col : ℚ)) (bStar B u.val u.isLt) = (c u : ℚ) * gsSqQ B u.val u.isLt := by
      unfold gsDot
      have hcast : ∀ col, (v col : ℚ) = ∑ j : Fin k, (c j : ℚ) * (B j col : ℚ) := fun col => by
        rw [hv col]; simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [hcast, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single u
        (fun j _ hju => by
          by_cases hgt : u.val < j.val
          · rw [hmax j hgt, Int.cast_zero]; exact Finset.sum_eq_zero fun _ _ => by ring
          · have hlt : j.val < u.val := by have := Fin.val_ne_of_ne hju; omega
            have hrow : ∀ col, (B j col : ℚ) = bStar B j.val j.isLt col +
                ∑ l : Fin j.val, gsMuQ B j.val l.val j.isLt (by omega) * bStar B l.val (by omega) col :=
              fun col => row_eq_bStar_sum B j.isLt col
            have h0 : ∑ col : Fin k, (B j col : ℚ) * bStar B u.val u.isLt col = 0 := by
              simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
              rw [Finset.sum_comm (s := Finset.univ (α := Fin k)),
                  show ∑ col : Fin k, bStar B j.val j.isLt col * bStar B u.val u.isLt col =
                    gsDot (bStar B u.val u.isLt) (bStar B j.val j.isLt) from by unfold gsDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _,
                  (bStar_props B hdet u.val u.isLt).1 j.val hlt, zero_add]
              exact Finset.sum_eq_zero fun t _ => by
                have ht : ∑ col : Fin k, gsMuQ B j.val t.val j.isLt (by omega) * bStar B t.val (by omega) col * bStar B u.val u.isLt col =
                    gsMuQ B j.val t.val j.isLt (by omega) * gsDot (bStar B u.val u.isLt) (bStar B t.val (by omega)) := by
                  unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                rw [ht, (bStar_props B hdet u.val u.isLt).1 t.val (by omega), mul_zero]
            simp_rw [mul_assoc, ← Finset.mul_sum, h0, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      have hrow : ∀ col, (B u col : ℚ) = bStar B u.val u.isLt col +
          ∑ l : Fin u.val, gsMuQ B u.val l.val u.isLt (by omega) * bStar B l.val (by omega) col :=
        fun col => row_eq_bStar_sum B u.isLt col
      have hu_dot : ∑ col : Fin k, (B u col : ℚ) * bStar B u.val u.isLt col = gsSqQ B u.val u.isLt := by
        simp_rw [hrow, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
        have hsum0 : ∑ t : Fin u.val, ∑ col : Fin k,
            gsMuQ B u.val t.val u.isLt (by omega) * bStar B t.val (by omega) col * bStar B u.val u.isLt col = 0 :=
          Finset.sum_eq_zero fun t _ => by
            have ht : ∑ col : Fin k, gsMuQ B u.val t.val u.isLt (by omega) * bStar B t.val (by omega) col * bStar B u.val u.isLt col =
                gsMuQ B u.val t.val u.isLt (by omega) * gsDot (bStar B u.val u.isLt) (bStar B t.val (by omega)) := by
              unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [ht, (bStar_props B hdet u.val u.isLt).1 t.val t.isLt, mul_zero]
        rw [hsum0, add_zero]; rfl
      simp_rw [mul_assoc, ← Finset.mul_sum, hu_dot]
    conv_lhs => unfold gsDot bStarProj
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin k))]
    have hsum0 : ∑ t : Fin lo, ∑ col : Fin k,
        (gsDot (fun c => (v c : ℚ)) (bStar B t.val (by omega)) / gsSqQ B t.val (by omega)) *
          bStar B t.val (by omega) col * bStar B u.val u.isLt col = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have ht : ∑ col : Fin k,
            (gsDot (fun c => (v c : ℚ)) (bStar B t.val (by omega)) / gsSqQ B t.val (by omega)) *
              bStar B t.val (by omega) col * bStar B u.val u.isLt col =
            (gsDot (fun c => (v c : ℚ)) (bStar B t.val (by omega)) / gsSqQ B t.val (by omega)) *
              gsDot (bStar B u.val u.isLt) (bStar B t.val (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [ht, (bStar_props B hdet u.val u.isLt).1 t.val (by omega), mul_zero]
    rw [hsum0, sub_zero]
    exact hv_dot
  have hcs : gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) ^ 2 ≤
      gsSqProjQ B lo hlo v * gsSqQ B u.val u.isLt := by
    have hnn : 0 ≤ gsDot (fun col => gsSqQ B u.val u.isLt * bStarProj B lo hlo v col -
        gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) * bStar B u.val u.isLt col)
        (fun col => gsSqQ B u.val u.isLt * bStarProj B lo hlo v col -
        gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) * bStar B u.val u.isLt col) := by
      unfold gsDot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : gsDot (fun col => gsSqQ B u.val u.isLt * bStarProj B lo hlo v col -
        gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) * bStar B u.val u.isLt col)
        (fun col => gsSqQ B u.val u.isLt * bStarProj B lo hlo v col -
        gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) * bStar B u.val u.isLt col) =
        gsSqQ B u.val u.isLt * (gsSqProjQ B lo hlo v * gsSqQ B u.val u.isLt -
          gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt) ^ 2) := by
      set d := gsSqQ B u.val u.isLt; set dp := gsDot (bStarProj B lo hlo v) (bStar B u.val u.isLt)
      have h1 : ∀ col, (d * bStarProj B lo hlo v col - dp * bStar B u.val u.isLt col) *
          (d * bStarProj B lo hlo v col - dp * bStar B u.val u.isLt col) =
          d ^ 2 * (bStarProj B lo hlo v col * bStarProj B lo hlo v col) -
          2 * d * dp * (bStarProj B lo hlo v col * bStar B u.val u.isLt col) +
          dp ^ 2 * (bStar B u.val u.isLt col * bStar B u.val u.isLt col) := fun _ => by ring
      unfold gsDot; simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change d ^ 2 * gsSqProjQ B lo hlo v - 2 * d * dp * dp + dp ^ 2 * d = d * (gsSqProjQ B lo hlo v * d - dp ^ 2)
      ring
    rw [hexp] at hnn
    have hpos := (bStar_props B hdet u.val u.isLt).2.1
    nlinarith only [hnn, hpos]
  rw [hdot_u] at hcs
  have hcu_sq : (1 : ℚ) ≤ (c u : ℚ) ^ 2 := by
    have h1 : (1 : Int) ≤ (c u) ^ 2 := by rcases lt_or_gt_of_ne hcu with h | h <;> nlinarith
    exact_mod_cast h1
  have hpos := (bStar_props B hdet u.val u.isLt).2.1
  have h1 : gsSqQ B u.val u.isLt ^ 2 ≤ ((c u : ℚ) * gsSqQ B u.val u.isLt) ^ 2 := by
    rw [mul_pow]; nlinarith only [hcu_sq, sq_nonneg (gsSqQ B u.val u.isLt)]
  nlinarith only [h1, hcs, hpos]

/-- Any `v` in `span_ℤ(B[0..lo-1])` has `gsSqProjQ B lo v = 0`. -/
theorem gsSqProjQ_eq_zero_of_lt {k lo : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hlo : lo ≤ k) {v : Fin k → Int} {c : Fin k → Int}
    (hc0 : ∀ j : Fin k, lo ≤ j.val → c j = 0)
    (hv : ∀ col : Fin k, v col = ∑ j : Fin k, c j * B j col) :
    gsSqProjQ B lo hlo v = 0 := by
  have hb_span : ∀ col, bStarProj B lo hlo v col =
      ∑ u : Fin lo, ((∑ j : Fin k, if j.val < lo then (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) else 0) -
        gsDot (fun c' => (v c' : ℚ)) (bStar B u.val (by omega)) / gsSqQ B u.val (by omega)) * bStar B u.val (by omega) col := by
    intro col; unfold bStarProj
    have hv_exp : (v col : ℚ) = ∑ u : Fin lo,
        (∑ j : Fin k, if j.val < lo then (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) else 0) *
          bStar B u.val (by omega) col := by
      have h1 : (v col : ℚ) = ∑ j : Fin k, if j.val < lo then (c j : ℚ) * (B j col : ℚ) else 0 := by
        rw [hv col]; simp only [Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hjl
        · rfl
        · rw [hc0 j (by omega), Int.cast_zero, zero_mul]
      rw [h1]
      have h2 : ∀ j : Fin k, (if j.val < lo then (c j : ℚ) * (B j col : ℚ) else 0) =
          ∑ u : Fin lo, (if j.val < lo then (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) else 0) *
            bStar B u.val (by omega) col := fun j => by
        split_ifs with hjl
        · rw [row_eq_bStar_sum B j.isLt col, mul_add, Finset.mul_sum]
          have hsplit : ∑ u : Fin lo, (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) *
              bStar B u.val (by omega) col =
              (c j : ℚ) * bStar B j.val j.isLt col +
              ∑ t : Fin j.val, (c j : ℚ) * (gsMuQ B j.val t.val j.isLt (by omega) * bStar B t.val (by omega) col) := by
            have heq : (Finset.univ : Finset (Fin lo)) =
                insert ⟨j.val, hjl⟩ ((Finset.univ.filter fun u : Fin lo => u.val < j.val) ∪ (Finset.univ.filter fun u : Fin lo => j.val < u.val)) := by
              ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
              rcases lt_trichotomy u.val j.val with h | h | h
              · exact Or.inr (Or.inl h)
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inr h)
            rw [heq, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_filter]; omega),
                Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
            simp only [↓reduceIte, mul_one]
            have hgt0 : ∑ u ∈ Finset.univ.filter (fun u : Fin lo => j.val < u.val),
                (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) *
                  bStar B u.val (by omega) col = 0 :=
              Finset.sum_eq_zero fun u hu => by
                have hgt := (Finset.mem_filter.mp hu).2
                rw [if_neg (by omega), if_neg (by omega), mul_zero, zero_mul]
            rw [hgt0, add_zero]; congr 1
            refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa only [Fin.mk.injEq] using h))
              (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
              (fun u hu => by
                have hlt := (Finset.mem_filter.mp hu).2
                rw [if_neg (by omega), if_pos hlt]; ring)
          exact hsplit.symm
        · exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
      simp_rw [h2]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    rw [hv_exp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  unfold gsSqProjQ gsDot
  calc ∑ col : Fin k, bStarProj B lo hlo v col * bStarProj B lo hlo v col
      = ∑ col : Fin k, bStarProj B lo hlo v col * ∑ u : Fin lo,
          ((∑ j : Fin k, if j.val < lo then (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) else 0) -
            gsDot (fun c' => (v c' : ℚ)) (bStar B u.val (by omega)) / gsSqQ B u.val (by omega)) * bStar B u.val (by omega) col :=
        Finset.sum_congr rfl fun col _ => by rw [hb_span col]
    _ = ∑ u : Fin lo, ((∑ j : Fin k, if j.val < lo then (c j : ℚ) * (if u.val = j.val then 1 else if u.val < j.val then gsMuQ B j.val u.val j.isLt (by omega) else 0) else 0) -
          gsDot (fun c' => (v c' : ℚ)) (bStar B u.val (by omega)) / gsSqQ B u.val (by omega)) * gsDot (bStarProj B lo hlo v) (bStar B u.val (by omega)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by unfold gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun col _ => by ring
    _ = 0 := Finset.sum_eq_zero fun u _ => by rw [bStarProj_orth hdet hlo v u, mul_zero]

/-- Helper: finds the maximum nonzero index `≥ lo` of a function `c : Fin k → Int`. -/
theorem exists_max_nz_ge {k lo : Nat} {c : Fin k → Int} (hex : ∃ j : Fin k, lo ≤ j.val ∧ c j ≠ 0) :
    ∃ u : Fin k, lo ≤ u.val ∧ c u ≠ 0 ∧ ∀ j : Fin k, u.val < j.val → c j = 0 := by
  let S : Finset (Fin k) := Finset.univ.filter fun j => lo ≤ j.val ∧ c j ≠ 0
  have hne : S.Nonempty := by obtain ⟨j, hj1, hj2⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hj2⟩⟩
  obtain ⟨u, huS, humax⟩ := S.exists_max_image Fin.val hne
  have ⟨hu1, hu2⟩ := (Finset.mem_filter.mp huS).2
  refine ⟨u, hu1, hu2, fun j hju => ?_⟩
  by_contra hcj
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hcj⟩
  have := humax j hjS; omega

/-- If `SameRowBlock a n B0 B` and `v ∈ InBlockSpan B a hi` (`hi ≤ a + n`),
then `v ∈ InBlockSpan B0 a (a + n)`! -/
theorem inBlockSpan_of_sameRowBlock {k a n hi : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (han : a + n ≤ k) (hhi : hi ≤ a + n) (hblk : SameRowBlock a n B0 B)
    {v : Fin k → Int} (hv : InBlockSpan B a hi v) :
    InBlockSpan B0 a (a + n) v := by
  obtain ⟨c, h0, ⟨j0, hj0_lo, hj0_hi, hcj0⟩, hsum⟩ := hv
  have hrow_exp : ∀ j : Fin k, ∃ d : Fin k → Int,
      (j.val < a + n → ∀ u : Fin k, a + n ≤ u.val → d u = 0) ∧
      ∀ col : Fin k, B j col = ∑ u : Fin k, d u * B0 u col := fun j => by
    by_cases hja : j.val < a
    · exact ⟨fun u => if u = j then 1 else 0, fun _ u hu => if_neg (fun h => by subst h; omega), fun col => by
        rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [if_neg hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]; exact congrFun (hblk.fixLeft j hja) col⟩
    · by_cases hjn : j.val < a + n
      · obtain ⟨d, hd0, hd⟩ := hblk.spanBlock j (by omega) hjn
        exact ⟨d, fun _ => hd0, hd⟩
      · exact ⟨fun u => if u = j then 1 else 0, fun h => absurd h hjn, fun col => by
          rw [Finset.sum_eq_single j (fun u _ hu => by dsimp only; rw [if_neg hu, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, one_mul]; exact congrFun (hblk.fixRight j (by omega)) col⟩
  choose D hD0 hD using hrow_exp
  let c' : Fin k → Int := fun u => ∑ j : Fin k, c j * D j u
  have hc'0 : ∀ u : Fin k, a + n ≤ u.val → c' u = 0 := fun u hu => Finset.sum_eq_zero fun j _ => by
    by_cases hji : hi ≤ j.val
    · rw [h0 j hji, zero_mul]
    · rw [hD0 j (by omega) u hu, mul_zero]
  have hv' : ∀ col : Fin k, v col = ∑ u : Fin k, c' u * B0 u col := fun col => by
    rw [hsum col]; simp_rw [hD _ col, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_; dsimp only [c']; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hex : ∃ u : Fin k, a ≤ u.val ∧ u.val < a + n ∧ c' u ≠ 0 := by
    by_contra hall; push Not at hall
    have hc'lt : ∀ u : Fin k, a ≤ u.val → c' u = 0 := fun u hu => by
      by_cases hun : u.val < a + n
      · exact hall u hu hun
      · exact hc'0 u (by omega)
    have hproj0 : gsSqProjQ B0 a (by omega) v = 0 := gsSqProjQ_eq_zero_of_lt hdet0 (by omega) hc'lt hv'
    obtain ⟨umax, hum1, hum2, hum3⟩ := exists_max_nz_ge ⟨j0, hj0_lo, hcj0⟩
    have hproj_pos : 0 < gsSqProjQ B a (by omega) v :=
      lt_of_lt_of_le (bStar_props B hdet umax.val umax.isLt).2.1 (gsSqProjQ_ge_gsSqQ_max hdet (by omega) hsum hum1 hum2 hum3)
    have hsame : gsSqProjQ B a (by omega) v = gsSqProjQ B0 a (by omega) v :=
      gsSqProjQ_eq_of_prefix (by omega) (fun i hi' hia => hblk.fixLeft ⟨i, hi'⟩ hia) v
    linarith only [hproj0, hproj_pos, hsame]
  exact ⟨c', hc'0, hex, hv'⟩

/-- Convenience corollary: `InBlockSpan` lower bound on `B_init` implies `L_lo_sq ≤ gsSqQ B a`
for any `B` in `SameRowBlock a n B_init B`. -/
theorem gsSqQ_ge_of_inBlockSpan {k a n : Nat} {B_init B : Fin k → Fin k → Int} {L_lo_sq : ℚ}
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hn1 : 1 ≤ n) (han : a + n ≤ k) (hblk : SameRowBlock a n B_init B)
    (hL : ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v) :
    L_lo_sq ≤ gsSqQ B a (by omega) := by
  rw [gsSqProjQ_eq_gsSqQ_of_prefix (B := B_init) (by omega) (fun i hi hia => hblk.fixLeft ⟨i, hi⟩ hia)]
  exact hL (B ⟨a, by omega⟩) (inBlockSpan_of_sameRowBlock hdet0 hdet han le_rfl hblk (inBlockSpan_self B (by omega) han))

-- =====================================================================
-- Section 2: Tail-Scaling & `fpLLLRange_s8_step0_block`
-- =====================================================================

/-- Scales rows `r ≥ m` by powers of `2` so `2^{211} ≤ gsSqQ B_sc r ≤ 2^{213}`, while keeping rows `r < m` identical. -/
private theorem step0_scale_tail {k m : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hm : m ≤ k)
    (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) :
    ∃ (e : Fin k → Nat) (B_sc : Fin k → Fin k → Int),
      (∀ r : Fin k, r.val < m → e r = 0) ∧
      (∀ r c : Fin k, B_sc r c = (2 ^ e r : Int) * B r c) ∧
      (Matrix.of B_sc).det ≠ 0 ∧
      (∀ r (hr : r < k), bStar B_sc r hr = fun col => (2 ^ e ⟨r, hr⟩ : ℚ) * bStar B r hr col) ∧
      (∀ r (hr : r < k), gsSqQ B_sc r hr = (4 : ℚ) ^ e ⟨r, hr⟩ * gsSqQ B r hr) ∧
      (∀ r (hr : r < k), m ≤ r → (2 : ℚ) ^ 211 ≤ gsSqQ B_sc r hr) ∧
      (∀ r (hr : r < k), gsSqQ B_sc r hr ≤ (2 : ℚ) ^ 213) := by
  have hex_e : ∀ r : Fin k, ∃ er : Nat,
      (r.val < m → er = 0) ∧
      (m ≤ r.val → (2 : ℚ) ^ 211 ≤ (4 : ℚ) ^ er * gsSqQ B r.val r.isLt) ∧
      (4 : ℚ) ^ er * gsSqQ B r.val r.isLt ≤ (2 : ℚ) ^ 213 := fun r => by
    by_cases hrm : r.val < m
    · exact ⟨0, fun _ => rfl, fun h => by omega, by rw [pow_zero, one_mul]; exact hgs r.val r.isLt⟩
    · have hpos : 0 < gsSqQ B r.val r.isLt := (bStar_props B hdet r.val r.isLt).2.1
      have hex : ∃ n : Nat, (2 : ℚ) ^ 211 ≤ (4 : ℚ) ^ n * gsSqQ B r.val r.isLt := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℚ) ^ 211 / gsSqQ B r.val r.isLt)
        refine ⟨N, ?_⟩
        have h4 : (N : ℚ) ≤ (4 : ℚ) ^ N := by
          exact_mod_cast (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 4) (n := N)))
        rw [← div_le_iff₀ hpos]; exact hN.le.trans h4
      classical
      let er := Nat.find hex
      have hge : (2 : ℚ) ^ 211 ≤ (4 : ℚ) ^ er * gsSqQ B r.val r.isLt := Nat.find_spec hex
      have hle : (4 : ℚ) ^ er * gsSqQ B r.val r.isLt ≤ (2 : ℚ) ^ 213 := by
        cases her : er with
        | zero => rw [pow_zero, one_mul]; exact hgs r.val r.isLt
        | succ er' =>
          have hlt : (4 : ℚ) ^ er' * gsSqQ B r.val r.isLt < (2 : ℚ) ^ 211 :=
            not_le.mp (Nat.find_min hex (by dsimp only [er] at her; omega))
          rw [pow_succ', mul_assoc]
          have h213 : (4 : ℚ) * (2 : ℚ) ^ 211 = (2 : ℚ) ^ 213 := by
            rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add]
          linarith only [hlt, h213]
      exact ⟨er, fun h => absurd h hrm, fun _ => hge, hle⟩
  choose e he0 hege hele using hex_e
  let B_sc : Fin k → Fin k → Int := fun r c => (2 ^ e r : Int) * B r c
  have hdet_sc : (Matrix.of B_sc).det ≠ 0 := by
    have hmat : Matrix.of B_sc = Matrix.diagonal (fun r : Fin k => (2 ^ e r : Int)) * Matrix.of B := by
      ext r c; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, B_sc]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ => by positivity) hdet
  have hbStar_sc : ∀ r (hr : r < k), bStar B_sc r hr = fun col => (2 ^ e ⟨r, hr⟩ : ℚ) * bStar B r hr col := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ihr =>
      intro hr; funext col; rw [bStar, bStar]; dsimp only
      have hrow_sc : (B_sc ⟨r, hr⟩ col : ℚ) = (2 ^ e ⟨r, hr⟩ : ℚ) * (B ⟨r, hr⟩ col : ℚ) := by
        dsimp only [B_sc]; push_cast; rfl
      rw [hrow_sc, mul_sub, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu := ihr u.val u.isLt (by omega)
      have hdot : gsDot (fun c => (B_sc ⟨r, hr⟩ c : ℚ)) (bStar B_sc u.val (by omega)) =
          (2 ^ e ⟨r, hr⟩ : ℚ) * (2 ^ e ⟨u.val, by omega⟩ : ℚ) *
          gsDot (fun c => (B ⟨r, hr⟩ c : ℚ)) (bStar B u.val (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [congrFun hu c]; dsimp only [B_sc]; push_cast; ring
      have hsq : gsDot (bStar B_sc u.val (by omega)) (bStar B_sc u.val (by omega)) =
          (2 ^ e ⟨u.val, by omega⟩ : ℚ) ^ 2 * gsDot (bStar B u.val (by omega)) (bStar B u.val (by omega)) := by
        unfold gsDot; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_; rw [congrFun hu c]; ring
      have hp2 : (2 ^ e ⟨u.val, by omega⟩ : ℚ) ≠ 0 := by positivity
      have hgs_nz : gsDot (bStar B u.val (by omega)) (bStar B u.val (by omega)) ≠ 0 :=
        (bStar_props B hdet u.val (by omega)).2.1.ne'
      rw [hdot, hsq, congrFun hu col]
      field_simp [hp2, hgs_nz]
  have hgs_sc : ∀ r (hr : r < k), gsSqQ B_sc r hr = (4 : ℚ) ^ e ⟨r, hr⟩ * gsSqQ B r hr := fun r hr => by
    unfold gsSqQ gsDot; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [congrFun (hbStar_sc r hr) c, show (4 : ℚ) ^ e ⟨r, hr⟩ = ((2 : ℚ) ^ e ⟨r, hr⟩) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num]]
    ring
  exact ⟨e, B_sc, he0, fun _ _ => rfl, hdet_sc, hbStar_sc, hgs_sc,
    fun r hr hrm => by rw [hgs_sc r hr]; exact hege ⟨r, hr⟩ hrm,
    fun r hr => by rw [hgs_sc r hr]; exact hele ⟨r, hr⟩⟩

/-- **Block-Localized Wide `fpLLLRange` (`G k ≤ 2^80, M_sq = 2^213, S1 = 2^110`):**
Requires `hL_min` ONLY on `InBlockSpan B_init lo hi v` (never involving rows `≥ hi`), by running
`fpLLLRange_s8_step0` on `m := hi` with tail-scaled `B_sc` and lifting the resulting unimodular
block transform back to `B_init`! -/
theorem fpLLLRange_s8_step0_block {regions : MemoryRegions} {image : Image}
    {myBase sb k lo hi ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_k : hi ≤ k)
    (hGk_le : G k ≤ (2 : ℚ) ^ 80)
    (hG_const : ∀ a, lo ≤ a → G a = G lo)
    (hL_min : 0 < lo → lo < hi → ∀ v, InBlockSpan B_init lo hi v → L_lo_sq ≤ gsSqProjQ B_init lo (by omega) v)
    (hgs_prev : 0 < lo → gsSqQ B_init (lo - 1) (by omega) ≤ (2 : ℚ) ^ 211)
    (hL_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_init (lo - 1) (by omega) * G (lo - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G lo)
    (hB_mem0 : ∀ r (hr : r < k) c (hc : c < k), getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hchol0 : FPCholeskyInvTight B_init (fun a b => getS s0 (muTriAddr sb a b) 7) (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 0 (136 / 100) G)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = 0#64) (hx15 : s0.getReg .x15 = 0#64) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      Bf = stateToMat sb k B_init sf ∧
      SameRowBlock lo (hi - lo) B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      FPCholeskyInvTight Bf (fun a b => getS sf (muTriAddr sb a b) 7) (fun a => getS sf (dEntryAddr sb a) 14) hi 384 0 (136 / 100) G ∧
      (∀ r (hr : r ≤ hi), bD (gramMat Bf) r ≤ bD (gramMat B_init) r) := by
  obtain ⟨e, B_sc, he0, hBsc_def, hdet_sc, hbStar_sc, hgs_sc_eq, hgs_sc_ge, hgs_sc_le⟩ :=
    step0_scale_tail hchol0.hdet hhi_k hgs0
  have hBsc_lt : ∀ r (hr : r < k), r < hi → B_sc ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hrh => by
    funext c; rw [hBsc_def ⟨r, hr⟩ c, he0 ⟨r, hr⟩ hrh, pow_zero, one_mul]
  have hBsc0_eq : stateToMat sb hi B_sc s0 = B_sc := funext fun r => funext fun c => by
    dsimp only [stateToMat]; split_ifs with hrh
    · rw [hB_mem0 r.val r.isLt c.val c.isLt, ← congrFun (hBsc_lt r.val r.isLt hrh) c]
    · rfl
  have hchol_sc0 : FPCholeskyInvTight B_sc (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 0 (136 / 100) G :=
    step0_chol_prefix_congr hchol0 hdet_sc (fun i hi' hil => hBsc_lt i hi' (by omega)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  set L_cap : ℚ := min L_lo_sq ((2 : ℚ) ^ 211)
  have hL_min_sc : 0 < lo → (hlohi : lo < hi) → ∀ B : Fin k → Fin k → Int,
      HermiteSVP.Gen.SameRowLat B B_sc →
      (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_sc ⟨r, hr⟩) → L_cap ≤ gsSqQ B lo (by omega) := by
    intro hlo0 hlohi B hlat hfix
    rw [gsSqProjQ_eq_gsSqQ_of_prefix (B := B_sc) (by omega) (fun i hi' hil => hfix i hi' (Or.inl hil))]
    obtain ⟨Urow, hrow⟩ := hlat.2 ⟨lo, by omega⟩
    have hdetB : (Matrix.of B).det ≠ 0 := by
      choose V hV using hlat.1
      have hmat : Matrix.of B_sc = Matrix.of V * Matrix.of B := by
        ext r c; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hV r c
      intro hz; apply hdet_sc; rw [hmat, Matrix.det_mul, hz, mul_zero]
    have hex_ge : ∃ j : Fin k, lo ≤ j.val ∧ Urow j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : gsSqProjQ B_sc lo (by omega) (B ⟨lo, by omega⟩) = 0 :=
        gsSqProjQ_eq_zero_of_lt hdet_sc (by omega) hall hrow
      have hpos : 0 < gsSqQ B lo (by omega) := (bStar_props B hdetB lo (by omega)).2.1
      rw [gsSqProjQ_eq_gsSqQ_of_prefix (B := B_sc) (by omega) (fun i hi' hil => hfix i hi' (Or.inl hil))] at hpos
      linarith only [h0, hpos]
    obtain ⟨u, hu_lo, hcu, hmax⟩ := exists_max_nz_ge hex_ge
    by_cases hu_hi : hi ≤ u.val
    · calc L_cap ≤ (2 : ℚ) ^ 211 := min_le_right _ _
        _ ≤ gsSqQ B_sc u.val u.isLt := hgs_sc_ge u.val u.isLt hu_hi
        _ ≤ gsSqProjQ B_sc lo (by omega) (B ⟨lo, by omega⟩) := gsSqProjQ_ge_gsSqQ_max hdet_sc (by omega) hrow hu_lo hcu hmax
    · rw [gsSqProjQ_eq_of_prefix (B1 := B_init) (by omega) (fun i hi' hil => hBsc_lt i hi' (by omega))]
      refine (min_le_left _ _).trans (hL_min hlo0 hlohi (B ⟨lo, by omega⟩) ⟨Urow, fun j hj => hmax j (by omega),
        ⟨u, hu_lo, by omega, hcu⟩, fun col => ?_⟩)
      rw [hrow col]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjh : j.val < hi
      · rw [congrFun (hBsc_lt j.val j.isLt hjh) col]
      · rw [hmax j (by omega), zero_mul, zero_mul]
  have hL_gap_sc : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_sc (lo - 1) (by omega) * G (lo - 1) ≤ (136 / 100 : ℚ) * L_cap * G lo := fun hlo0 hlohi => by
    rw [step0_gsSq_congr_prefix hchol0.hdet hdet_sc (by omega) (fun i hi' hir => hBsc_lt i hi' (by omega))]
    dsimp only [L_cap]
    rcases le_total L_lo_sq ((2 : ℚ) ^ 211) with hle | hge
    · rw [min_eq_left hle]; exact hL_gap hlo0 hlohi
    · rw [min_eq_right hge]
      have hG_le : G (lo - 1) ≤ G lo := by rw [← hG_const k (by omega)]; exact hchol0.hG_le (lo - 1) (by omega)
      have hG_nn : 0 ≤ G (lo - 1) := by linarith only [hchol0.hG_ge1 (lo - 1)]
      have hGlo_nn : 0 ≤ G lo := by linarith only [hchol0.hG_ge1 lo]
      calc gsSqQ B_init (lo - 1) (by omega) * G (lo - 1)
          ≤ (2 : ℚ) ^ 211 * G lo := mul_le_mul (hgs_prev hlo0) hG_le hG_nn (by positivity)
        _ ≤ (136 / 100 : ℚ) * (2 : ℚ) ^ 211 * G lo := by nlinarith only [hGlo_nn, (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 211)]
  obtain ⟨sf, r, hpcf, hmf, hcsf, hx10f, hInv_sc⟩ :=
    fpLLLRange_s8_step0 hslice hL hmy mem hk1 hk65 hlo_hi le_rfl hhi_k hGk_le hG_const hL_min_sc hL_gap_sc
      hBsc0_eq hchol_sc0 hgs_sc_le
      (fun r hr hrk => by
        unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
        have h0 := hrow0 r hrk; unfold rowSqS at h0; rw [pow_zero, div_one, rowSqQ_eq_sum] at h0
        exact (Finset.sum_congr rfl fun c _ => by rw [congrFun (hBsc_lt r hrk hr) c]).le.trans h0)
      (fun r hr hrk c => by rw [congrFun (hBsc_lt r hrk hr) c]; exact hB156_0 r hrk c)
      hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  set Bscf := stateToMat sb hi B_sc sf
  set Bf := stateToMat sb k B_init sf
  obtain ⟨hlat_sc, hdet_sc_abs, hfix_sc, hgs_scf, hrow_scf, hB156_scf, hchol_scf, hspan_sc, hbD_sc⟩ := hInv_sc
  have hBf_lt : ∀ r (hr : r < k), r < hi → Bf ⟨r, hr⟩ = Bscf ⟨r, hr⟩ := fun r hr hrh => funext fun c => by
    dsimp only [Bf, Bscf, stateToMat]; rw [ite_eq_left hr, ite_eq_left hrh]
  have hBf_ge : ∀ r (hr : r < k), hi ≤ r → Bf ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hrh => funext fun c => by
    dsimp only [Bf, stateToMat]; rw [ite_eq_left hr]
    have hsb := mem.hsb_lt
    have hmul : r * k + c.val < 65 * 65 := by
      have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hneq : ∀ w < 4, ¬LLLRangeMod sb k lo hi 0 (bEntryAddr sb k r c.val + 8 * w) := fun w hw hm' => by
      have hge1 : hi * k ≤ r * k := Nat.mul_le_mul_right k hrh
      unfold LLLRangeMod LLLBodyMod CholMod LovTestMod SizeRedMod StoreRowMod SwapRowsMod
        bEntryAddr dEntryAddr muTriAddr fpSlotAddr Step0.OFF_PB0 OFF_MU OFF_D OFF_FP_TB OFF_S0_STK
        OFF_DIVTMP OFF_BTMP OFF_MU_ROW OFF_R_ROW at hm'
      rcases hm' with h | h | h | ⟨r', hr'1, hr'2, hsr | hst | ⟨_, hsw⟩⟩
      · omega
      · omega
      · omega
      · rcases hsr with h | h | h | h | h | h
        · omega
        · omega
        · omega
        · have hlt1 : r' * k + k ≤ hi * k := by
            have := Nat.mul_le_mul_right k (show r' + 1 ≤ hi by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
        · omega
        · exact h.1 rfl
      · rcases hst with h | ⟨j', hj', h⟩ | h
        · omega
        · have htri : r' * (r' - 1) / 2 + j' < 2080 := by
            have := Nat.mul_le_mul (show r' ≤ 64 by omega) (show r' - 1 ≤ 63 by omega); omega
          omega
        · omega
      · rcases hsw with h | h | h
        · have hlt1 : (r' - 1) * k + k ≤ hi * k := by
            have := Nat.mul_le_mul_right k (show r' - 1 + 1 ≤ hi by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
        · have hlt1 : r' * k + k ≤ hi * k := by
            have := Nat.mul_le_mul_right k (show r' + 1 ≤ hi by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
        · exact h.1 rfl
    exact (getS_congr fun w hw => hmf.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega) (hneq w hw)).trans (hB_mem0 r hr c.val c.isLt)
  -- Build unimodular block matrix M = [[A, 0], [0, I]] with Bscf = M * B_sc AND Bf = M * B_init!
  have hrow_M : ∀ r : Fin k, ∃ crow : Fin k → Int,
      (r.val < hi → ∀ j : Fin k, hi ≤ j.val → crow j = 0) ∧
      (hi ≤ r.val → ∀ j : Fin k, crow j = if j = r then 1 else 0) ∧
      (∀ col : Fin k, Bscf r col = ∑ j : Fin k, crow j * B_sc j col) ∧
      (∀ col : Fin k, Bf r col = ∑ j : Fin k, crow j * B_init j col) := fun r => by
    by_cases hrh : r.val < hi
    · by_cases hrl : r.val < lo
      · refine ⟨fun j => if j = r then 1 else 0, fun _ j hj => if_neg (fun h => by subst h; omega),
          fun h => absurd hrh (by omega), fun col => ?_, fun col => ?_⟩
        · rw [Finset.sum_eq_single r (fun j _ hj => by dsimp only; rw [if_neg hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, one_mul]; exact congrFun (hfix_sc r.val r.isLt (Or.inl hrl)) col
        · rw [Finset.sum_eq_single r (fun j _ hj => by dsimp only; rw [ite_eq_right hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, one_mul]
          rw [congrFun (hBf_lt r.val r.isLt hrh) col]
          dsimp only [Bscf]
          rw [congrFun (hfix_sc r.val r.isLt (Or.inl hrl)) col, congrFun (hBsc_lt r.val r.isLt hrh) col]
      · obtain ⟨cr, hcr0, hcr⟩ := hspan_sc r.val r.isLt (by omega) hrh
        refine ⟨cr, fun _ => hcr0, fun h => absurd hrh (by omega), hcr, fun col => ?_⟩
        rw [congrFun (hBf_lt r.val r.isLt hrh) col]
        dsimp only [Bscf]
        rw [hcr col]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjh : j.val < hi
        · rw [congrFun (hBsc_lt j.val j.isLt hjh) col]
        · rw [hcr0 j (by omega), zero_mul, zero_mul]
    · refine ⟨fun j => if j = r then 1 else 0, fun h => absurd h hrh, fun _ _ => rfl, fun col => ?_, fun col => ?_⟩
      · rw [Finset.sum_eq_single r (fun j _ hj => by dsimp only; rw [if_neg hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]; exact congrFun (hfix_sc r.val r.isLt (Or.inr (by omega))) col
      · rw [Finset.sum_eq_single r (fun j _ hj => by dsimp only; rw [if_neg hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]; exact congrFun (hBf_ge r.val r.isLt (by omega)) col
  choose M hM0 hMge hMBsc hMBf using hrow_M
  have hM_mul_sc : Matrix.of Bscf = Matrix.of M * Matrix.of B_sc := by
    ext r c; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hMBsc r c
  have hM_mul_init : Matrix.of Bf = Matrix.of M * Matrix.of B_init := by
    ext r c; simp only [Matrix.mul_apply, Matrix.of_apply]; exact hMBf r c
  have hM_det_abs : |(Matrix.of M).det| = 1 := by
    have h1 := hdet_sc_abs
    rw [hM_mul_sc, Matrix.det_mul, abs_mul] at h1
    have hpos : 0 < |(Matrix.of B_sc).det| := abs_pos.mpr hdet_sc
    nlinarith only [h1, hpos]
  have hdet_Bf_abs : |(Matrix.of Bf).det| = |(Matrix.of B_init).det| := by
    rw [hM_mul_init, Matrix.det_mul, abs_mul, hM_det_abs, one_mul]
  have hdet_Bf_nz : (Matrix.of Bf).det ≠ 0 := fun hz => by
    rw [hz, abs_zero] at hdet_Bf_abs; exact hchol0.hdet (abs_eq_zero.mp hdet_Bf_abs.symm)
  have hsameLat : HermiteSVP.AnthropicLattice.FPBridge.SameRowLat B_init Bf := by
    refine ⟨fun i => ⟨M i, hMBf i⟩, ?_⟩
    have hsq1 : (Matrix.of M).det * (Matrix.of M).det = 1 := by
      rcases abs_eq (by decide : (0 : Int) ≤ 1) |>.mp hM_det_abs with h | h <;> rw [h] <;> decide
    let Minv : Matrix (Fin k) (Fin k) Int := (Matrix.of M).det • (Matrix.of M).adjugate
    have hMinv : Minv * Matrix.of Bf = Matrix.of B_init := by
      dsimp only [Minv]
      rw [hM_mul_init, ← Matrix.mul_assoc, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.one_mul]
      ext r c; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      rw [← mul_assoc, hsq1, one_mul]
    exact fun i => ⟨fun j => Minv i j, fun col => by
      have := congrFun (congrFun hMinv i) col
      simpa only [Matrix.mul_apply, Matrix.of_apply] using this.symm⟩
  have hblk_f : SameRowBlock lo (hi - lo) B_init Bf :=
    ⟨hsameLat,
     fun i hi' => (hBf_lt i.val i.isLt (by omega)).trans ((hfix_sc i.val i.isLt (Or.inl hi')).trans (hBsc_lt i.val i.isLt (by omega))),
     fun i hi' => hBf_ge i.val i.isLt (by omega),
     fun i hi1 hi2 => ⟨M i, fun j hj => hM0 i (by omega) j (by omega), hMBf i⟩⟩
  have hchol_f : FPCholeskyInvTight Bf (fun a b => getS sf (muTriAddr sb a b) 7)
      (fun a => getS sf (dEntryAddr sb a) 14) hi 384 0 (136 / 100) G :=
    step0_chol_prefix_congr hchol_scf hdet_Bf_nz (fun i hi' hih => hBf_lt i hi' hih) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have hgs_f : ∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213 := fun l hl => by
    by_cases hlh : l < hi
    · rw [step0_gsSq_congr_prefix hchol_scf.hdet hdet_Bf_nz hl (fun i hi' hir => hBf_lt i hi' (by omega))]
      exact hgs_scf l hl
    · have hgs_eq : gsSqQ Bf l hl = gsSqQ B_init l hl := by
        have hb1 : bD (gramMat Bf) l = bD (gramMat B_init) l := by
          have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := l) (Nat.zero_le lo) (by omega) hblk_f
          simpa only [Nat.zero_add] using (step0_bD_congr_block hchol0.hdet hdet_Bf_nz hsub (by omega)).2
        have hb2 : bD (gramMat Bf) (l + 1) = bD (gramMat B_init) (l + 1) := by
          have hsub := step0_sameRowBlock_of_sub (a1 := 0) (q1 := l + 1) (Nat.zero_le lo) (by omega) hblk_f
          simpa only [Nat.zero_add] using (step0_bD_congr_block hchol0.hdet hdet_Bf_nz hsub (by omega)).2
        have hsp : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
            (bD (gramMat M) (l + 1) : ℚ) = (bD (gramMat M) l : ℚ) * gsSqQ M l hl := fun M hM => by
          rw [bD_eq_prod_gsSqQ M hM (by omega : l + 1 ≤ k), bD_eq_prod_gsSqQ M hM (by omega : l ≤ k),
              Fin.prod_univ_castSucc]; rfl
        have hp : (0 : ℚ) < (bD (gramMat B_init) l : ℚ) := by
          rw [bD_eq_prod_gsSqQ B_init hchol0.hdet (by omega : l ≤ k)]
          exact Finset.prod_pos fun (j : Fin l) _ => (bStar_props B_init hchol0.hdet j.val (by omega)).2.1
        have hb1Q : (bD (gramMat Bf) l : ℚ) = (bD (gramMat B_init) l : ℚ) := by exact_mod_cast hb1
        have hb2Q : (bD (gramMat Bf) (l + 1) : ℚ) = (bD (gramMat B_init) (l + 1) : ℚ) := by exact_mod_cast hb2
        exact mul_left_cancel₀ hp.ne' (by rw [← hb1Q, ← hsp Bf hdet_Bf_nz, hb2Q, hsp B_init hchol0.hdet, hb1Q])
      rw [hgs_eq]; exact hgs0 l hl
  have hrow_f : ∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2 := fun r hr => by
    by_cases hrh : r < hi
    · unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
      have h0 := hrow_scf r hrh hr; unfold rowSqS at h0; rw [pow_zero, div_one, rowSqQ_eq_sum] at h0
      exact (Finset.sum_congr rfl fun c _ => by rw [congrFun (hBf_lt r hr hrh) c]).le.trans h0
    · unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
      have h0 := hrow0 r hr; unfold rowSqS at h0; rw [pow_zero, div_one, rowSqQ_eq_sum] at h0
      exact (Finset.sum_congr rfl fun c _ => by rw [congrFun (hBf_ge r hr (by omega)) c]).le.trans h0
  have hB156_f : ∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := fun r hr c => by
    by_cases hrh : r < hi
    · rw [congrFun (hBf_lt r hr hrh) c]; exact hB156_scf r hrh hr c
    · rw [congrFun (hBf_ge r hr (by omega)) c]; exact hB156_0 r hr c
  have hbD_f : ∀ r (hr : r ≤ hi), bD (gramMat Bf) r ≤ bD (gramMat B_init) r := fun r hr => by
    have h1 : (bD (gramMat Bf) r : ℚ) = (bD (gramMat Bscf) r : ℚ) := by
      rw [bD_eq_prod_gsSqQ Bf hdet_Bf_nz (by omega), bD_eq_prod_gsSqQ Bscf hchol_scf.hdet (by omega)]
      exact Finset.prod_congr rfl fun i _ => step0_gsSq_congr_prefix hchol_scf.hdet hdet_Bf_nz (by omega)
        (fun j hj hji => hBf_lt j hj (by omega))
    have h2 : (bD (gramMat B_sc) r : ℚ) = (bD (gramMat B_init) r : ℚ) := by
      rw [bD_eq_prod_gsSqQ B_sc hdet_sc (by omega), bD_eq_prod_gsSqQ B_init hchol0.hdet (by omega)]
      exact Finset.prod_congr rfl fun i _ => step0_gsSq_congr_prefix hchol0.hdet hdet_sc (by omega)
        (fun j hj hji => hBsc_lt j hj (by omega))
    have hle : (bD (gramMat Bscf) r : ℚ) ≤ (bD (gramMat B_sc) r : ℚ) := by exact_mod_cast hbD_sc r hr
    exact Int.cast_le (R := ℚ).mp (h1.trans_le (hle.trans_eq h2))
  exact ⟨sf, Bf, r, hpcf, hmf, hcsf, hx10f, rfl, hblk_f, hdet_Bf_abs,
    fun r hr c hc => by dsimp only [Bf, stateToMat]; rw [ite_eq_left hr],
    hgs_f, hrow_f, hB156_f, hchol_f, hbD_f⟩

-- =====================================================================
-- Section 3: `DMUPrefixEq` Preservation Across Block Operations
-- =====================================================================

/-- Equality of Cholesky tables `D[0..a-1]` and `MU[0..a-1]` between `s0` and `s`. -/
def DMUPrefixEq (sb a : Nat) (s0 s : State) : Prop :=
  (∀ i < a, getS s (dEntryAddr sb i) 14 = getS s0 (dEntryAddr sb i) 14) ∧
  (∀ i < a, ∀ j < i, getS s (muTriAddr sb i j) 7 = getS s0 (muTriAddr sb i j) 7)

theorem dmuPrefixEq_refl (sb a : Nat) (s : State) : DMUPrefixEq sb a s s :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem dmuPrefixEq_trans {sb a : Nat} {s0 s1 s2 : State}
    (h1 : DMUPrefixEq sb a s0 s1) (h2 : DMUPrefixEq sb a s1 s2) : DMUPrefixEq sb a s0 s2 :=
  ⟨fun i hi => (h2.1 i hi).trans (h1.1 i hi), fun i hi j hj => (h2.2 i hi j hj).trans (h1.2 i hi j hj)⟩

theorem dmuPrefixEq_mono {sb a1 a2 : Nat} {s0 s : State} (h12 : a1 ≤ a2) (h : DMUPrefixEq sb a2 s0 s) :
    DMUPrefixEq sb a1 s0 s :=
  ⟨fun i hi => h.1 i (by omega), fun i hi j hj => h.2 i (by omega) j hj⟩

theorem dmuPrefixEq_of_mem {sb a : Nat} {s0 s1 s2 : State} (hmem : s1.mem = s2.mem)
    (h : DMUPrefixEq sb a s0 s1) : DMUPrefixEq sb a s0 s2 :=
  ⟨fun i hi => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h.1 i hi),
   fun i hi j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h.2 i hi j hj)⟩

theorem dmuPrefixEq_of_stk {sb a offLo offHi : Nat} {s0 s1 : State}
    (hsb : sb + REGION_AB_BYTES < 2 ^ 64) (ha : a ≤ 65) (hoff : offHi ≤ 2048)
    (hme : MemExcept s0 s1 (fun ad => InRange ad (sb + OFF_S0_STK + offLo) (sb + OFF_S0_STK + offHi))) :
    DMUPrefixEq sb a s0 s1 :=
  ⟨fun i hi => getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega)
      (by unfold InRange dEntryAddr OFF_D OFF_S0_STK; omega),
   fun i hi j hj => getS_congr fun w hw => hme.rdW_eq (by
      have htri : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
      unfold muTriAddr OFF_MU REGION_AB_BYTES at *; omega)
      (by have htri : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
          unfold InRange muTriAddr OFF_MU OFF_S0_STK; omega)⟩

private theorem blll_tri_lt {i j r j' : Nat} (hi : i < r) (hj : j < i) :
    i * (i - 1) / 2 + j < r * (r - 1) / 2 + j' := by
  have h1 : i * (i + 1) ≤ (r - 1) * r := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm (r - 1) r] at h1
  have h2 : i * (i - 1) / 2 + i = i * (i + 1) / 2 := by
    rcases i with _ | i'; · decide
    · obtain ⟨u, hu⟩ := (Nat.even_mul_pred_self (i' + 1)).two_dvd
      rw [show i' + 1 - 1 = i' by omega] at hu
      have hmul : (i' + 1) * (i' + 2) = 2 * (u + (i' + 1)) := by
        calc (i' + 1) * (i' + 2) = (i' + 1) * i' + (i' + 1) * 2 := by ring
          _ = 2 * u + (i' + 1) * 2 := by rw [hu]
          _ = 2 * (u + (i' + 1)) := by ring
      rw [show i' + 1 - 1 = i' by omega, show i' + 1 + 1 = i' + 2 by omega,
          hu, hmul, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h3 : i * (i + 1) / 2 ≤ r * (r - 1) / 2 := Nat.div_le_div_right h1
  omega

theorem dmuPrefixEq_of_lllRangeMod {sb k lo hi : Nat} {s0 s1 : State}
    (hsb : sb + REGION_AB_BYTES < 2 ^ 64) (hk65 : k ≤ 65) (hlo : lo ≤ hi) (hhi : hi ≤ k)
    (hme : MemExcept s0 s1 (LLLRangeMod sb k lo hi 0)) :
    DMUPrefixEq sb lo s0 s1 := by
  have hkk : 65 * 65 = 4225 := rfl
  refine ⟨fun i hi' => getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega) ?_,
    fun i hi' j hj => getS_congr fun w hw => hme.rdW_eq (by
      have htri : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
      unfold muTriAddr OFF_MU REGION_AB_BYTES at *; omega) ?_⟩
  · unfold LLLRangeMod LLLBodyMod CholMod LovTestMod SizeRedMod StoreRowMod SwapRowsMod
      dEntryAddr muTriAddr bEntryAddr fpSlotAddr OFF_D OFF_MU OFF_MU_ROW OFF_R_ROW OFF_DIVTMP OFF_FP_TB OFF_BTMP Step0.OFF_PB0 OFF_S0_STK
    rintro (h | h | h | ⟨r, hr1, hr2, hsr | hst | ⟨_, hsw⟩⟩)
    · omega
    · omega
    · omega
    · rcases hsr with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · have : r * k < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      · omega
      · exact h.1 rfl
    · rcases hst with h | ⟨j', hj', h⟩ | h
      · omega
      · have htri : r * (r - 1) / 2 + j' < 2080 := by have := Nat.mul_le_mul (show r ≤ 64 by omega) (show r - 1 ≤ 63 by omega); omega
        omega
      · omega
    · rcases hsw with h | h | h
      · have : (r - 1) * k < 65 * 65 := by have := Nat.mul_le_mul (show r - 1 ≤ 64 by omega) hk65; omega
        omega
      · have : r * k < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      · exact h.1 rfl
  · have htri_i : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
    unfold LLLRangeMod LLLBodyMod CholMod LovTestMod SizeRedMod StoreRowMod SwapRowsMod
      dEntryAddr muTriAddr bEntryAddr fpSlotAddr OFF_D OFF_MU OFF_MU_ROW OFF_R_ROW OFF_DIVTMP OFF_FP_TB OFF_BTMP Step0.OFF_PB0 OFF_S0_STK
    rintro (h | h | h | ⟨r, hr1, hr2, hsr | hst | ⟨_, hsw⟩⟩)
    · omega
    · omega
    · omega
    · rcases hsr with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · have : r * k < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      · omega
      · exact h.1 rfl
    · rcases hst with h | ⟨j', hj', h⟩ | h
      · omega
      · have hlt := blll_tri_lt (i := i) (j := j) (r := r) (j' := j') (by omega) hj
        omega
      · omega
    · rcases hsw with h | h | h
      · have : (r - 1) * k < 65 * 65 := by have := Nat.mul_le_mul (show r - 1 ≤ 64 by omega) hk65; omega
        omega
      · have : r * k < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      · exact h.1 rfl

theorem dmuPrefixEq_of_srRngMod {sb k lo hi : Nat} {s0 s1 : State}
    (hsb : sb + REGION_AB_BYTES < 2 ^ 64) (hk65 : k ≤ 65) (hlo : lo ≤ hi) (hhi : hi ≤ k)
    (hme : MemExcept s0 s1 (SizeRedRngMod sb k lo hi)) :
    DMUPrefixEq sb lo s0 s1 := by
  have hkk : 65 * 65 = 4225 := rfl
  refine ⟨fun i hi' => getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega) ?_,
    fun i hi' j hj => getS_congr fun w hw => hme.rdW_eq (by
      have htri : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
      unfold muTriAddr OFF_MU REGION_AB_BYTES at *; omega) ?_⟩
  · unfold SizeRedRngMod InRange CholMod SizeRedMod StoreRowMod
      dEntryAddr muTriAddr bEntryAddr fpSlotAddr OFF_D OFF_MU OFF_MU_ROW OFF_R_ROW OFF_DIVTMP OFF_FP_TB OFF_BTMP Step0.OFF_PB0 OFF_S0_STK
    rintro (h | h | ⟨r, hr1, hr2, hsr | hst⟩)
    · omega
    · omega
    · rcases hsr with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · have : r * k < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      · omega
      · exact h.1 rfl
    · rcases hst with h | ⟨j', hj', h⟩ | h
      · omega
      · have htri : r * (r - 1) / 2 + j' < 2080 := by have := Nat.mul_le_mul (show r ≤ 64 by omega) (show r - 1 ≤ 63 by omega); omega
        omega
      · omega
  · have htri_i : i * (i - 1) / 2 + j < 2080 := by have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
    unfold SizeRedRngMod InRange CholMod SizeRedMod StoreRowMod
      dEntryAddr muTriAddr bEntryAddr fpSlotAddr OFF_D OFF_MU OFF_MU_ROW OFF_R_ROW OFF_DIVTMP OFF_FP_TB OFF_BTMP Step0.OFF_PB0 OFF_S0_STK
    rintro (h | h | ⟨r, hr1, hr2, hsr | hst⟩)
    · omega
    · omega
    · rcases hsr with h | h | h | h | h | h
      · omega
      · omega
      · omega
      · have : r * k < 65 * 65 := by have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      · omega
      · exact h.1 rfl
    · rcases hst with h | ⟨j', hj', h⟩ | h
      · omega
      · have hlt := blll_tri_lt (i := i) (j := j) (r := r) (j' := j') (by omega) hj
        omega
      · omega

end Submission.Tower
