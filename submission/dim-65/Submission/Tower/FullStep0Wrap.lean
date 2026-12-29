import Submission.Step0.GenFPLLLTightLoop
import Submission.Tower.FullStep0DualRel
import Submission.Tower.FullStep0Handoff

/-!
# Tight Step 0 Cholesky, `DualSetup`, `FPEnum` & Dual Relative-Error Wrappers (`FullStep0Wrap`)

Clean, reusable tight wrappers powered by `FPCholeskyInvTight` (`B = 37/10`, `M = 27/20`,
`B_ur = 9/2`) supporting **`gsSqQ ≤ 2^302`, `G_hi ≤ 2^50`, `k ≤ 65`** with **0 RV64IM changes**:
1. `fsl_fpCholeskyInvTight_congr` — congruence of `FPCholeskyInvTight` across equal prefix rows.
2. `step0_universal_quotient_bound` — 10-line bound: `SameRowBlock` + `0.99-LLL` implies
   `gsSqQ B (a + r) ≤ (136/100)^(q - 1 - r) * R_max` (for `R_max ≥ max_{t<q} ‖B_ref[a+t]‖^2`).
3. `step0_D_bounds_tight` — `0 < D`, `D < 2^687`, `D ≥ 2^333`, `(1 ± 1/10000) * gsSqQ`.
4. `step0_mu_le_502_1000_tight` — `|MU(a+i, a+j)| ≤ (502/1000) * 2^384`.
5. `step0_dualSetupArithOk_tight` — `DualSetupArithOk q a MU D` for `gsSqQ ≤ 2^302` (`157`b headroom).
6. `step0_fpEnumArithOk_tight` — `FPEnumArithOk MU D a q aBound` for `D < 2^700` (`109`b headroom).
7. `step0_dual_rho_rel_tight` — uniform `η = 1/1001` dual relative error for `gsSqQ ≤ 2^302`,
   `G_hi ≤ 2^50`, `gsSqQ ≥ 2^{-50}`, `hgs_ratQ` (`28 / 2^16 ≤ 1 / 1001`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Gen HermiteSVP.FP
open Submission.Step0

-- =====================================================================
-- Section 1: Congruence & Universal Quotient Bound
-- =====================================================================

private theorem fsw_bStar_eq_of_rows_eq {k i : Nat} (hik : i ≤ k) {B1 B2 : Fin k → Fin k → Int}
    (h : ∀ r (hr : r < i), B1 ⟨r, by omega⟩ = B2 ⟨r, by omega⟩) :
    ∀ t (ht : t < i), bStar B1 t (by omega) = bStar B2 t (by omega) := by
  intro t; induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht; funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only; rw [congrFun (h t ht) c]; congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hrt : (fun r => (B1 ⟨t, by omega⟩ r : ℚ)) = fun r => (B2 ⟨t, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (h t ht) r]
    rw [iht u.val u.isLt (by omega), hrt]

theorem fsl_fpCholeskyInvTight_congr {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU1 MU2 : Nat → Nat → Int} {D1 D2 : Nat → Int}
    (hinv : FPCholeskyInvTight B1 MU1 D1 i P sh2 alpha G)
    (hB : ∀ r (hr : r < i), B2 ⟨r, Nat.lt_of_lt_of_le hr hinv.hi⟩ = B1 ⟨r, Nat.lt_of_lt_of_le hr hinv.hi⟩)
    (hdet : (Matrix.of B2).det ≠ 0)
    (hMU : ∀ a < i, ∀ b < a, MU2 a b = MU1 a b)
    (hD : ∀ a < i, D2 a = D1 a) :
    FPCholeskyInvTight B2 MU2 D2 i P sh2 alpha G := by
  have hi_le : i ≤ k := hinv.hi
  have hb := fsw_bStar_eq_of_rows_eq hi_le hB
  have hgs : ∀ a (ha : a < i), gsSqS B2 a (Nat.lt_of_lt_of_le ha hi_le) sh2 =
      gsSqS B1 a (Nat.lt_of_lt_of_le ha hi_le) sh2 := fun a ha => by
    unfold gsSqS gsSqQ; rw [hb a ha]
  have hmu : ∀ a b (ha : a < i) (hb' : b < a),
      gsMuQ B2 a b (Nat.lt_of_lt_of_le ha hi_le) (by omega) =
      gsMuQ B1 a b (Nat.lt_of_lt_of_le ha hi_le) (by omega) := fun a b ha hb' => by
    unfold gsMuQ; rw [hb b (by omega)]
    have hra : (fun r => (B2 ⟨a, Nat.lt_of_lt_of_le ha hi_le⟩ r : ℚ)) =
        fun r => (B1 ⟨a, Nat.lt_of_lt_of_le ha hi_le⟩ r : ℚ) := by
      funext r; rw [congrFun (hB a ha) r]
    rw [hra]
  exact ⟨hi_le, hdet, hinv.halpha_ge, hinv.halpha_le, hinv.hG_ge1, hinv.hG_le, hinv.hG_big,
    fun hi0 => by rw [hgs 0 hi0]; exact hinv.hlow0 hi0,
    fun hi0 => by rw [hD 0 hi0, hgs 0 hi0]; exact hinv.hD0_exact hi0,
    fun a b ha hb' => by rw [hmu a b ha hb']; exact hinv.hmu a b ha hb',
    fun a ha => by rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact hinv.hlov a ha,
    fun a ha => by rw [hD a ha, hgs a ha]; exact hinv.hD_err a ha,
    fun a b ha hb' => by rw [hMU a ha b hb', hmu a b ha hb']; exact hinv.hMU_err a b ha hb',
    fun a ha ha0 => by rw [hMU a ha 0 ha0, hmu a 0 ha ha0]; exact hinv.hMU0_err a ha ha0⟩

/-- Universal quotient bound on a `0.99-LLL`-reduced block `[a, a+q)` with `SameRowBlock` to `B_ref`:
every `gsSqQ B (a + r) ≤ (136/100)^(q - 1 - r) * R_max` whenever `rowSqQ B_ref (a + t) ≤ R_max`. -/
theorem step0_universal_quotient_bound {k a q : Nat} {B B_ref : Fin k → Fin k → Int} {R_max : ℚ}
    (hdet : (Matrix.of B).det ≠ 0) (hdet_ref : (Matrix.of B_ref).det ≠ 0)
    (haq : a + q ≤ k)
    (hsb : SameRowBlock a q B B_ref)
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega))
    (hrow : ∀ t (ht : t < q), rowSqQ B_ref (a + t) (by omega) ≤ R_max) :
    ∀ r (hr : r < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) ^ (q - 1 - r) * R_max := by
  have hchain : ∀ r s (hrs : r ≤ s) (hs : s < q),
      gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) ^ (s - r) * gsSqQ B (a + s) (by omega) := by
    intro r s
    induction s with
    | zero =>
      intro hrs _
      have hr0 : r = 0 := by omega
      subst hr0
      simp only [Nat.sub_self, pow_zero, one_mul, le_refl]
    | succ s ih =>
      intro hrs hs
      by_cases hre : r = s + 1
      · subst hre; simp only [Nat.sub_self, pow_zero, one_mul, le_refl]
      · have h1 := ih (by omega) (by omega)
        have h2 := hlov s hs
        have h3 : (136 / 100 : ℚ) ^ (s - r) * gsSqQ B (a + s) (by omega) ≤
            (136 / 100 : ℚ) ^ (s - r) * ((136 / 100 : ℚ) * gsSqQ B (a + s + 1) (by omega)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hexp : s + 1 - r = (s - r) + 1 := by omega
        rw [hexp, pow_succ]
        have heq_idx : gsSqQ B (a + s + 1) (by omega) = gsSqQ B (a + (s + 1)) (by omega) := by
          congr 1
        calc gsSqQ B (a + r) (by omega)
            ≤ (136 / 100 : ℚ) ^ (s - r) * ((136 / 100 : ℚ) * gsSqQ B (a + s + 1) (by omega)) := h1.trans h3
          _ = (136 / 100 : ℚ) ^ (s - r) * (136 / 100 : ℚ) * gsSqQ B (a + (s + 1)) (by omega) := by
              rw [heq_idx, ← mul_assoc]
  intro r hr
  -- Some `B_ref[a + t]` (`t < q`) has a nonzero GS coefficient on some `s ∈ [r, q)`
  have hex : ∃ t : Nat, ∃ _ht : t < q, ∃ s : Nat, ∃ _hs : s < q, r ≤ s ∧
      gsSqQ B (a + s) (by omega) ≤ rowSqQ B_ref (a + t) (by omega) := by
    choose c hc_zero hc_eq using fun t : Fin q => hsb.spanBlock ⟨a + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hsome : ∃ t : Fin q, ∃ j : Fin k, a + r ≤ j.val ∧ j.val < a + q ∧ c t j ≠ 0 := by
      by_contra hall
      push Not at hall
      let C : Matrix (Fin (a + q)) (Fin (a + r)) ℚ := fun i j =>
        if hi : i.val < a then if i.val = j.val then 1 else 0
        else (c ⟨i.val - a, by omega⟩ ⟨j.val, by omega⟩ : ℚ)
      have hdep : ¬LinearIndependent ℚ C := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hle
        omega
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨α, hα_sum, i0, hα_nz⟩ := hdep
      let α_full : Fin k → ℚ := fun i => if hi : i.val < a + q then α ⟨i.val, hi⟩ else 0
      have hlin_comb : ∑ i : Fin k, α_full i • (fun col : Fin k => (B_ref i col : ℚ)) = 0 := by
        funext col
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsum_eq : ∑ i : Fin k, α_full i * (B_ref i col : ℚ) =
            ∑ i : Fin (a + q), α i * (∑ j : Fin (a + r), C i j * (B ⟨j.val, by omega⟩ col : ℚ)) := by
          have h1 : ∑ i : Fin k, α_full i * (B_ref i col : ℚ) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < a + q), α_full i * (B_ref i col : ℚ) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
            have hge : ¬(i.val < a + q) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [α_full]; simp only [hge, ↓reduceDIte, zero_mul]
          rw [h1]
          refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun i hi => ?_)
          have hiaq : i.val < a + q := (Finset.mem_filter.mp hi).2
          dsimp only [α_full]; simp only [hiaq, ↓reduceDIte]
          congr 1
          by_cases hia : i.val < a
          · rw [congrFun (hsb.fixLeft i hia) col]
            have hsum_d : ∑ j : Fin (a + r), C ⟨i.val, hiaq⟩ j * (B ⟨j.val, by omega⟩ col : ℚ) =
                (B ⟨i.val, by omega⟩ col : ℚ) := by
              have hi_mem : (⟨i.val, by omega⟩ : Fin (a + r)) ∈ Finset.univ := Finset.mem_univ _
              rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
              · dsimp only [C]; simp only [hia, ↓reduceDIte, ↓reduceIte, one_mul]
              · intro j _ hj; dsimp only [C]; simp only [hia, ↓reduceDIte]
                rw [ite_eq_right (fun heq => hj (Fin.ext heq.symm)), zero_mul]
              · intro h; exact absurd hi_mem h
            rw [hsum_d]
          · have hceq := hc_eq ⟨i.val - a, by omega⟩ col
            have heq_i : (⟨a + (i.val - a), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
            rw [heq_i] at hceq
            rw [hceq, Int.cast_sum]
            symm
            have h2 : ∑ j : Fin k, ((c ⟨i.val - a, by omega⟩ j * B j col : Int) : ℚ) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < a + r),
                  (c ⟨i.val - a, by omega⟩ j : ℚ) * (B j col : ℚ) := by
              simp_rw [Int.cast_mul]
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
              have hge : a + r ≤ j.val := by
                by_contra hlt; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              by_cases hltq : j.val < a + q
              · rw [hall ⟨i.val - a, by omega⟩ j hge hltq]; simp only [Int.cast_zero, zero_mul]
              · rw [hc_zero ⟨i.val - a, by omega⟩ j (by omega)]; simp only [Int.cast_zero, zero_mul]
            rw [h2]
            refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
              (fun j1 _ j2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ => by dsimp only [C]; simp only [hia, ↓reduceDIte])
        rw [hsum_eq]
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by
          rw [← Finset.sum_mul]
          have hj0 := congrFun hα_sum j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj0
          rw [hj0, zero_mul]
      have hdetQ : (Matrix.of fun i j => (B_ref i j : ℚ)).det ≠ 0 := by
        have h : (Matrix.of fun i j => (B_ref i j : ℚ)).det = ((Matrix.of B_ref).det : ℚ) := by
          rw [Int.cast_det]; congr 1
        rw [h]; exact_mod_cast hdet_ref
      have hli_ref : LinearIndependent ℚ (fun i : Fin k => (fun col : Fin k => (B_ref i col : ℚ))) :=
        Matrix.linearIndependent_rows_of_det_ne_zero hdetQ
      have h0 := (Fintype.linearIndependent_iff.mp hli_ref) α_full hlin_comb ⟨i0.val, by omega⟩
      dsimp only [α_full] at h0; simp only [i0.isLt, ↓reduceDIte] at h0
      exact hα_nz h0
    obtain ⟨t, j0, hjr, hjq, hcj0⟩ := hsome
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k => a + r ≤ j.val ∧ j.val < a + q ∧ c t j ≠ 0
    have hS_ne : S.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr, hjq, hcj0⟩⟩
    let vals : Finset Nat := S.image Fin.val
    have hvals_ne : vals.Nonempty := hS_ne.image _
    let smax : Nat := vals.max' hvals_ne
    have hsm_mem : smax ∈ vals := Finset.max'_mem vals hvals_ne
    obtain ⟨js, hjs_S, hjs_val⟩ := Finset.mem_image.mp hsm_mem
    have ⟨hjs_lo, hjs_hi, hjs_nz⟩ := (Finset.mem_filter.mp hjs_S).2
    have hjs_max : ∀ j : Fin k, smax < j.val → c t j = 0 := fun j hgt => by
      by_contra hne
      by_cases hjlt : j.val < a + q
      · have hle := Finset.le_max' vals j.val (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hjlt, hne⟩))
        omega
      · exact hne (hc_zero t j (by omega))
    have hdot_row_self : gsDot (fun col => (B ⟨smax, by omega⟩ col : ℚ)) (bStar B smax (by omega)) =
        gsSqQ B smax (by omega) := by
      have hr : (fun col => (B ⟨smax, by omega⟩ col : ℚ)) = fun col =>
          bStar B smax (by omega) col + ∑ l : Fin smax, gsMuQ B smax l.val (by omega) (by omega) * bStar B l.val (by omega) col :=
        funext (row_eq_bStar_sum B (by omega))
      rw [hr]
      have hadd : gsDot (fun col => bStar B smax (by omega) col + ∑ l : Fin smax, gsMuQ B smax l.val (by omega) (by omega) * bStar B l.val (by omega) col)
          (bStar B smax (by omega)) =
          gsDot (bStar B smax (by omega)) (bStar B smax (by omega)) +
          gsDot (fun col => ∑ l : Fin smax, gsMuQ B smax l.val (by omega) (by omega) * bStar B l.val (by omega) col) (bStar B smax (by omega)) := by
        simp only [gsDot, add_mul, Finset.sum_add_distrib]
      rw [hadd, gsDot_sum_left, Finset.sum_eq_zero fun l _ => by
        rw [gsDot_smul_left, gsDot_comm, (bStar_props B hdet smax (by omega)).1 l.val l.isLt, mul_zero], add_zero]
      rfl
    have hdot_row_lt : ∀ (j : Nat) (hj : j < smax),
        gsDot (fun col => (B ⟨j, by omega⟩ col : ℚ)) (bStar B smax (by omega)) = 0 := fun j hj => by
      have hr : (fun col => (B ⟨j, by omega⟩ col : ℚ)) = fun col =>
          bStar B j (by omega) col + ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * bStar B l.val (by omega) col :=
        funext (row_eq_bStar_sum B (by omega))
      rw [hr]
      have hadd : gsDot (fun col => bStar B j (by omega) col + ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * bStar B l.val (by omega) col)
          (bStar B smax (by omega)) =
          gsDot (bStar B j (by omega)) (bStar B smax (by omega)) +
          gsDot (fun col => ∑ l : Fin j, gsMuQ B j l.val (by omega) (by omega) * bStar B l.val (by omega) col) (bStar B smax (by omega)) := by
        simp only [gsDot, add_mul, Finset.sum_add_distrib]
      rw [hadd, gsDot_comm, (bStar_props B hdet smax (by omega)).1 j hj, zero_add,
          gsDot_sum_left, Finset.sum_eq_zero fun l _ => by
        rw [gsDot_smul_left, gsDot_comm, (bStar_props B hdet smax (by omega)).1 l.val (by omega), mul_zero]]
    have hdot : gsDot (fun col => (B_ref ⟨a + t.val, by omega⟩ col : ℚ)) (bStar B smax (by omega)) =
        (c t js : ℚ) * gsSqQ B smax (by omega) := by
      unfold gsDot
      have hB_eq : ∀ col, (B_ref ⟨a + t.val, by omega⟩ col : ℚ) = ∑ j : Fin k, (c t j : ℚ) * (B j col : ℚ) := fun col => by
        rw [hc_eq t col]; simp only [Int.cast_sum, Int.cast_mul]
      simp_rw [hB_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single js]
      · simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        have heq_js : js = ⟨smax, by omega⟩ := Fin.ext hjs_val
        have hself := hdot_row_self
        unfold gsDot at hself
        simpa only [heq_js] using hself
      · intro j _ hne
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hne_v : j.val ≠ smax := fun h => hne (Fin.ext (by omega))
        by_cases hgt : smax < j.val
        · rw [hjs_max j hgt, Int.cast_zero, zero_mul]
        · have hlt : j.val < smax := by omega
          change (c t j : ℚ) * gsDot (fun col => (B ⟨j.val, by omega⟩ col : ℚ)) (bStar B smax (by omega)) = 0
          rw [hdot_row_lt j.val hlt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ js) h
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun col => (B_ref ⟨a + t.val, by omega⟩ col : ℚ)) (bStar B smax (by omega))
    have hcs' : gsDot (fun col => (B_ref ⟨a + t.val, by omega⟩ col : ℚ)) (bStar B smax (by omega)) ^ 2 ≤
        rowSqQ B_ref (a + t.val) (by omega) * gsSqQ B smax (by omega) := by
      have hsq_b : ∑ i : Fin k, bStar B smax (by omega) i ^ 2 = gsSqQ B smax (by omega) := by
        unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun _ _ => sq _
      rw [rowSqQ_eq_sum, ← hsq_b]
      exact hcs
    have hgs_p := (bStar_props B hdet smax (by omega)).2.1
    have hc1 : (1 : ℚ) ≤ (c t js : ℚ) ^ 2 := by
      have : (1 : Int) ≤ c t js ^ 2 := by have := Int.one_le_abs hjs_nz; nlinarith only [this, sq_abs (c t js)]
      exact_mod_cast this
    have hle_gs : gsSqQ B smax (by omega) ≤ rowSqQ B_ref (a + t.val) (by omega) := by
      rw [hdot, mul_pow] at hcs'
      have h1 : gsSqQ B smax (by omega) ^ 2 ≤ (c t js : ℚ) ^ 2 * gsSqQ B smax (by omega) ^ 2 := by
        nlinarith only [hc1, sq_nonneg (gsSqQ B smax (by omega))]
      have h2 := h1.trans hcs'
      rw [sq] at h2
      exact le_of_mul_le_mul_right h2 hgs_p
    refine ⟨t.val, t.isLt, smax - a, by omega, by omega, ?_⟩
    simpa only [show a + (smax - a) = smax by omega] using hle_gs
  obtain ⟨t, ht, s, hs, hrs, hle⟩ := hex
  calc gsSqQ B (a + r) (by omega)
      ≤ (136 / 100 : ℚ) ^ (s - r) * gsSqQ B (a + s) (by omega) := hchain r s hrs hs
    _ ≤ (136 / 100 : ℚ) ^ (q - 1 - r) * R_max :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (hle.trans (hrow t ht))
          (bStar_props B hdet (a + s) (by omega)).2.1.le (by positivity)

-- =====================================================================
-- Section 2: Tight `D` & `MU` Bounds (`gsSqQ ≤ 2^302`, `G_hi ≤ 2^50`)
-- =====================================================================

/-- Tight `D` bounds from `FPCholeskyInvTight B MU D (a + q) 384 0 (136/100) G`
covering **`gsSqQ ≤ 2^302`** and **`G k ≤ 2^50`** (`0 < D`, `2^333 ≤ D < 2^687`). -/
theorem step0_D_bounds_tight {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 302)
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ G (a + r) * gsSqQ B (a + r) (by omega)) :
    ∀ r (hr : r < q),
      0 < D (a + r) ∧
      (D (a + r) : ℚ) < (2 : ℚ) ^ 687 ∧
      (2 : ℚ) ^ 333 ≤ (D (a + r) : ℚ) ∧
      (9999 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ∧
      (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) := by
  intro r hr
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsm : G (a + r) * (37 / 10 : ℚ) ^ (a + r) / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hP_pos (by norm_num)]
    have hmul : G (a + r) * (37 / 10 : ℚ) ^ (a + r) ≤ G k * (37 / 10 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_le (a + r) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [hchol.hG_ge1 k])
    linarith only [hmul, hchol.hG_big]
  have hgs_p : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have herr := hchol.hD_err (a + r) (by omega)
  rw [gsSqS_zero] at herr
  have hab := abs_le.mp (herr.trans (mul_le_mul_of_nonneg_right hsm hgs_p.le))
  have hlo : (9999 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 := by linarith only [hab.1]
  have hhi : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) := by linarith only [hab.2]
  have hposQ : (0 : ℚ) < (D (a + r) : ℚ) :=
    (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
  have hposI : 0 < D (a + r) := by exact_mod_cast hposQ
  have hG_ar : G (a + r) ≤ (2 : ℚ) ^ 50 := (hchol.hG_le (a + r) (by omega)).trans hG_le
  have hgs_lb : (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + r) (by omega) := by
    have h1 := hlow r hr
    have h2 := mul_le_mul_of_nonneg_right hG_ar hgs_p.le
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 50)]
    linarith only [h1, h2]
  have hD_lb : (2 : ℚ) ^ 333 ≤ (D (a + r) : ℚ) := by
    have h1 := (le_div_iff₀ hP_pos).mp ((mul_le_mul_of_nonneg_left hgs_lb (by norm_num)).trans hlo)
    have h2 : (2 : ℚ) ^ 333 = (1 / 2 : ℚ) * ((1 / (2 : ℚ) ^ 50) * (2 : ℚ) ^ 384) := by
      have hp : (2 : ℚ) ^ 384 = (2 : ℚ) ^ 50 * (2 : ℚ) ^ 334 := by rw [← pow_add]
      have hp2 : (2 : ℚ) ^ 334 = 2 * (2 : ℚ) ^ 333 := by rw [pow_succ]; ring
      rw [hp, hp2]; field_simp
    have h4 := mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℚ) ≤ 9999 / 10000)
      (by positivity : 0 ≤ (1 / (2 : ℚ) ^ 50) * (2 : ℚ) ^ 384)
    rw [h2]; exact h4.trans (by linarith only [h1])
  have hD_ub : (D (a + r) : ℚ) < (2 : ℚ) ^ 687 := by
    have h1 := (div_le_iff₀ hP_pos).mp (hhi.trans (mul_le_mul_of_nonneg_left (hgs_le (a + r) (by omega)) (by norm_num)))
    calc (D (a + r) : ℚ)
        ≤ (10001 / 10000 : ℚ) * ((2 : ℚ) ^ 302 * (2 : ℚ) ^ 384) := by linarith only [h1]
      _ < (2 : ℚ) * ((2 : ℚ) ^ 302 * (2 : ℚ) ^ 384) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (2 : ℚ) ^ 687 := by rw [← pow_add, ← pow_succ']
  exact ⟨hposI, hD_ub, hD_lb, hlo, hhi⟩

/-- Tight `|MU|` bound from `FPCholeskyInvTight`: `|MU (a+i) (a+j)| ≤ (502/1000) * 2^384`. -/
theorem step0_mu_le_502_1000_tight {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (haq : a + q ≤ k)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G) :
    ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (502 / 1000 : ℝ) * (2 : ℝ) ^ 384 := by
  intro i hi j hj
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsm : (27 / 20 : ℚ) * (G (a + j) * (37 / 10 : ℚ) ^ (a + j) / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hmul : G (a + j) * (37 / 10 : ℚ) ^ (a + j) ≤ G k * (37 / 10 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_le (a + j) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)
    calc (27 / 20 : ℚ) * (G (a + j) * (37 / 10 : ℚ) ^ (a + j))
        ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
      _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left hchol.hG_big (by norm_num)
  have htri := abs_add_le
    ((MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega))
    (gsMuQ B (a + i) (a + j) (by omega) (by omega))
  rw [sub_add_cancel] at htri
  have hQ : |(MU (a + i) (a + j) : ℚ)| ≤ (502 / 1000 : ℚ) * (2 : ℚ) ^ 384 := by
    rw [abs_div, abs_of_pos hP_pos] at htri
    exact (div_le_iff₀ hP_pos).mp (by linarith only [htri, hchol.hMU_err (a + i) (a + j) (by omega) (by omega), hsm, hchol.hmu (a + i) (a + j) (by omega) (by omega)])
  have hR := (Rat.cast_le (K := ℝ)).mpr hQ
  simpa only [Rat.cast_abs, Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hR

-- =====================================================================
-- Section 3: Tight `DualSetupArithOk` (`157`b headroom)
-- =====================================================================

private theorem fsw_pow_8_5_28 : (8 / 5 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 19 := by
  have hnat : 8 ^ 28 ≤ 2 ^ 19 * 5 ^ 28 := by decide
  have hr : (8 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 19 * (5 : ℝ) ^ 28 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ 28)]
  exact hr

/-- Tight `DualSetupArithOk q a MU D` covering **`gsSqQ ≤ 2^302`, `G_hi ≤ 2^50`** (`fpDualD < 2^738 ≪ 2^895`). -/
theorem step0_dualSetupArithOk_tight {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 302)
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ G (a + r) * gsSqQ B (a + r) (by omega)) :
    DualSetupArithOk q a MU D := by
  have hDb := step0_D_bounds_tight haq hk65 hchol hG_le hgs_le hlow
  have hmu502 := step0_mu_le_502_1000_tight haq hchol
  have hmu : ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ 384 :=
    fun i hi j hj => (hmu502 i hi j hj).trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_pos (by norm_num : (0 : ℝ) < 2) 384).le)
  have hPK : (20 * q : ℝ) ≤ (2 : ℝ) ^ 384 :=
    (by exact_mod_cast (by omega : 20 * q ≤ 1024) : (20 * q : ℝ) ≤ (2 : ℝ) ^ 10).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have hLInv_bd := fpDualLInv_abs_le hmu hPK
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  refine ⟨fun r hr => (hDb r hr).1, ?_, ?_, ?_⟩
  · intro r hr
    unfold fpDualD
    have hnum_lt : (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 687 := (hDb (q - 1) (by omega)).2.1
    have hden_ge : (2 : ℚ) ^ 333 ≤ (D (a + (q - 1 - r)) : ℚ) := (hDb (q - 1 - r) (by omega)).2.2.1
    have hden_pos : (0 : Int) < D (a + (q - 1 - r)) := (hDb (q - 1 - r) (by omega)).1
    have hq_le : (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - r)) < (2 : Int) ^ 738 := by
      rw [Int.ediv_lt_iff_lt_mul hden_pos]
      have hQ : (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 738 * (D (a + (q - 1 - r)) : ℚ) := by
        calc (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384
            < (2 : ℚ) ^ 687 * (2 : ℚ) ^ 384 := mul_lt_mul_of_pos_right hnum_lt (by positivity)
          _ = (2 : ℚ) ^ 1071 := by rw [← pow_add]
          _ = (2 : ℚ) ^ 738 * (2 : ℚ) ^ 333 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 738 * (D (a + (q - 1 - r)) : ℚ) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
      exact_mod_cast hQ
    exact lt_trans hq_le (pow_lt_pow_right₀ (by decide) (by decide))
  · intro i hi j hj
    have h1 := hLInv_bd i hi j hj
    have h2 : (8 / 5 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 19 := by
      have hp : (8 / 5 : ℝ) ^ (i - j) ≤ (8 / 5 : ℝ) ^ 28 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hp, fsw_pow_8_5_28]
    have hR : (|fpDualLInv 384 MU a i j| : ℝ) < (2 : ℝ) ^ 447 := by
      calc _ ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (2 : ℝ) ^ 384 := h1
        _ < (2 : ℝ) ^ 19 * (2 : ℝ) ^ 384 := mul_lt_mul_of_pos_right h2 hP_pos
        _ = (2 : ℝ) ^ 403 := by rw [← pow_add]
        _ < (2 : ℝ) ^ 447 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact_mod_cast hR
  · intro i hi j hj m hjm hmi
    let P2 : Int := (2 : Int) ^ 384
    have hP2_cast : (P2 : ℝ) = (2 : ℝ) ^ 384 := by dsimp only [P2]; rw [Int.cast_pow, Int.cast_ofNat]
    have hP2_pos : (0 : Int) < P2 := pow_pos (by decide) 384
    let term : Nat → Int := fun t => (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / P2
    have hterm_le : ∀ t ∈ Finset.Ico (j + 1) m, (|term t| : ℝ) ≤ (2 : ℝ) ^ 404 := fun t ht => by
      have ⟨hjt, htm⟩ := Finset.mem_Ico.mp ht
      have hL : (|fpDualLInv 384 MU a i t| : ℝ) ≤ (2 : ℝ) ^ 403 := by
        have hp : (8 / 5 : ℝ) ^ (i - t) - 1 ≤ (2 : ℝ) ^ 19 := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8 / 5) (show i - t ≤ 28 by omega)
          linarith only [this, fsw_pow_8_5_28]
        calc _ ≤ ((8 / 5 : ℝ) ^ (i - t) - 1) * (2 : ℝ) ^ 384 := hLInv_bd i hi t (by omega)
          _ ≤ (2 : ℝ) ^ 19 * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right hp hP_pos.le
          _ = (2 : ℝ) ^ 403 := by rw [← pow_add]
      have hM : (|MU (a + t) (a + j)| : ℝ) ≤ (2 : ℝ) ^ 384 :=
        (hmu t (by omega) j (by omega)).trans (mul_le_of_le_one_left hP_pos.le (by norm_num))
      have hdiv := Int.mul_ediv_add_emod (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) P2
      have hrem0 := Int.emod_nonneg (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) hP2_pos.ne'
      have hrem1 := Int.emod_lt_of_pos (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) hP2_pos
      have hcast : ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) =
          (term t : ℝ) * (2 : ℝ) ^ 384 + (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 : Int) : ℝ) := by
        rw [← hP2_cast]; dsimp only [term]
        exact_mod_cast (by rw [mul_comm _ P2]; exact hdiv.symm : fpDualLInv 384 MU a i t * MU (a + t) (a + j) = _ * P2 + _)
      have habs_cast : (|fpDualLInv 384 MU a i t * MU (a + t) (a + j)| : ℝ) =
          (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) := by push_cast; exact abs_mul _ _
      have hrem_R0 : 0 ≤ (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 : Int) : ℝ) := by exact_mod_cast hrem0
      have hrem_R1 : (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
        rw [← hP2_cast]; exact_mod_cast hrem1
      have hprod := mul_le_mul hL hM (abs_nonneg _) (by positivity)
      have h404 : (2 : ℝ) ^ 403 + 1 ≤ (2 : ℝ) ^ 404 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 403 := one_le_pow₀ (by norm_num)
        calc (2 : ℝ) ^ 403 + 1 ≤ (2 : ℝ) ^ 403 + (2 : ℝ) ^ 403 := add_le_add le_rfl h1
          _ = (2 : ℝ) ^ 404 := by rw [pow_succ (2 : ℝ) 403]; ring
      rw [abs_le]; constructor
      · have hlb : -(|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) ≤
            ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) := by
          rw [Int.cast_mul, neg_mul, ← habs_cast]; exact neg_abs_le _
        have hstep : -((2 : ℝ) ^ 403 + 1) * (2 : ℝ) ^ 384 ≤ (term t : ℝ) * (2 : ℝ) ^ 384 := by
          have : -(2 : ℝ) ^ 403 * (2 : ℝ) ^ 384 ≤ (term t : ℝ) * (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 := by
            linarith only [hcast, hrem_R1, hlb, hprod]
          linarith only [this]
        exact (neg_le_neg h404).trans (le_of_mul_le_mul_right hstep hP_pos)
      · have hub : ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) ≤
            (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) := by
          rw [Int.cast_mul, ← habs_cast]; exact le_abs_self _
        have hstep : (term t : ℝ) * (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 403 * (2 : ℝ) ^ 384 := by
          linarith only [hcast, hrem_R0, hub, hprod]
        exact (le_of_mul_le_mul_right hstep hP_pos).trans ((le_add_of_nonneg_right zero_le_one).trans h404)
    have hsum_R : ((|∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) ≤ 28 * (2 : ℝ) ^ 404 := by
      have hcard : ((Finset.Ico (j + 1) m).card : ℝ) ≤ 28 := by rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (j + 1) ≤ 28)
      calc _ ≤ ((∑ t ∈ Finset.Ico (j + 1) m, |term t| : Int) : ℝ) := by exact_mod_cast Finset.abs_sum_le_sum_abs term _
        _ = ∑ t ∈ Finset.Ico (j + 1) m, (|term t| : ℝ) := by rw [Int.cast_sum]; simp_rw [Int.cast_abs]
        _ ≤ ∑ _t ∈ Finset.Ico (j + 1) m, (2 : ℝ) ^ 404 := Finset.sum_le_sum hterm_le
        _ = ((Finset.Ico (j + 1) m).card : ℝ) * (2 : ℝ) ^ 404 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 28 * (2 : ℝ) ^ 404 := mul_le_mul_of_nonneg_right hcard (by positivity)
    have htri : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) ≤
        (|MU (a + i) (a + j)| : ℝ) + ((|∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) := by
      exact_mod_cast abs_add_le (MU (a + i) (a + j)) (∑ t ∈ Finset.Ico (j + 1) m, term t)
    have hM0 : (|MU (a + i) (a + j)| : ℝ) ≤ (2 : ℝ) ^ 384 :=
      (hmu i hi j hj).trans (mul_le_of_le_one_left hP_pos.le (by norm_num))
    have h384 : (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 404 := pow_le_pow_right₀ (by norm_num) (by decide)
    have h29 : (29 : ℝ) < (2 : ℝ) ^ 107 :=
      lt_of_lt_of_le (by norm_num : (29 : ℝ) < (2 : ℝ) ^ 5) (pow_le_pow_right₀ (by norm_num) (by decide))
    have hR : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) < (((2 : Int) ^ 511 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      calc _ ≤ (2 : ℝ) ^ 384 + 28 * (2 : ℝ) ^ 404 := by linarith only [htri, hM0, hsum_R]
        _ ≤ (2 : ℝ) ^ 404 + 28 * (2 : ℝ) ^ 404 := add_le_add h384 le_rfl
        _ = 29 * (2 : ℝ) ^ 404 := by ring
        _ < (2 : ℝ) ^ 107 * (2 : ℝ) ^ 404 := mul_lt_mul_of_pos_right h29 (by positivity)
        _ = (2 : ℝ) ^ 511 := by rw [← pow_add]
    exact Int.cast_lt.mp hR

-- =====================================================================
-- Section 4: Tight `step0_fpEnumArithOk_tight` (`D < 2^700`)
-- =====================================================================

private theorem fsw_tail_geom (m : Nat) :
    (∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1)) ≤ 503 / 997 := by
  have h1 : ∀ m, (∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1)) =
      (503 / 997 : ℝ) * (1 - (1503 / 2500 : ℝ) ^ m) := by
    intro m; induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hterm : (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ (m + 1) =
          (503 / 2500 : ℝ) * (1503 / 2500 : ℝ) ^ m := by
        have h1 : (1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ m = (1503 / 2500 : ℝ) ^ m := by
          rw [← div_pow]; congr 1; norm_num
        rw [pow_succ, ← div_div, show (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ m =
          (503 / 1000 : ℝ) * ((1503 / 1000 : ℝ) ^ m / (5 / 2 : ℝ) ^ m) by ring, h1]; ring
      rw [hterm, pow_succ]; ring
  rw [h1 m]; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1503 / 2500) m]

private theorem fsw_11_pow_5_2_27 : (11 : ℝ) * (5 / 2 : ℝ) ^ 27 < (2 : ℝ) ^ 40 := by
  have hnat : 11 * 5 ^ 27 < 2 ^ 67 := by decide
  have hR : (11 : ℝ) * (5 : ℝ) ^ 27 < (2 : ℝ) ^ 67 := by exact_mod_cast hnat
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 27)]
  calc (11 : ℝ) * (5 : ℝ) ^ 27 < (2 : ℝ) ^ 67 := hR
    _ = (2 : ℝ) ^ 40 * (2 : ℝ) ^ 27 := by rw [← pow_add]

private theorem fsw_fpTerm_nonneg {D_r sj xr : Int} (hDr : 0 ≤ D_r) : 0 ≤ fpTerm 384 D_r sj xr := by
  unfold fpTerm
  have hP : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  exact Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_self_nonneg _) hP.le) hDr) hP.le

private theorem fsw_u_abs_le_11 {D_r rem sj xr : Int}
    (hDr : (2 : ℝ) ^ 300 ≤ (D_r : ℝ)) (hrem_lt : (rem : ℝ) ≤ 103 * (D_r : ℝ))
    (hterm : fpTerm 384 D_r sj xr ≤ rem) :
    |(sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ)| ≤ 11 := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hDr_pos : (0 : ℝ) < (D_r : ℝ) := lt_of_lt_of_le (by positivity) hDr
  set u : Int := sj + xr * (2 : Int) ^ 384
  set u2 : Int := (u * u) / (2 : Int) ^ 384
  have h1 : (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ 384 ≤ (rem : ℝ) + 1 := by
    have hdiv := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u2 * D_r) hP2_pos
    have ht : (fpTerm 384 D_r sj xr : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hterm
    have hcast : (u2 : ℝ) * (D_r : ℝ) = (fpTerm 384 D_r sj xr : ℝ) * (2 : ℝ) ^ 384 +
        (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) := by
      unfold fpTerm; exact_mod_cast (by rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm : u2 * D_r = _ * (2 : Int) ^ 384 + _)
    have hrR : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr
      simpa only [Int.cast_pow, Int.cast_ofNat] using this
    rw [div_le_iff₀ hP_pos]; linarith only [hcast, hrR, mul_le_mul_of_nonneg_right ht hP_pos.le]
  have h2 : ((u : ℝ) / (2 : ℝ) ^ 384) ^ 2 ≤ 121 := by
    have hdiv := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u * u) hP2_pos
    have hcast : (u : ℝ) ^ 2 = (u2 : ℝ) * (2 : ℝ) ^ 384 + (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := by
      rw [sq]; exact_mod_cast (by dsimp only [u2]; rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm : u * u = u2 * (2 : Int) ^ 384 + _)
    have hrR : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr
      simpa only [Int.cast_pow, Int.cast_ofNat] using this
    have hu2_le : (u2 : ℝ) ≤ 104 * (2 : ℝ) ^ 384 := by
      have h1' := (div_le_iff₀ hP_pos).mp h1
      have h1D : (1 : ℝ) ≤ (D_r : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hDr
      have hr' := mul_le_mul_of_nonneg_right (show (rem : ℝ) + 1 ≤ 104 * (D_r : ℝ) by linarith only [hrem_lt, h1D]) hP_pos.le
      exact le_of_mul_le_mul_right (by linarith only [h1', hr']) hDr_pos
    have hP_sq : (2 : ℝ) ^ 384 ≤ ((2 : ℝ) ^ 384) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hP_pos.le (one_le_pow₀ (by norm_num))
    have hmul : (u2 : ℝ) * (2 : ℝ) ^ 384 ≤ 104 * ((2 : ℝ) ^ 384) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hu2_le hP_pos.le; rw [sq]; linarith only [this]
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ 384) ^ 2)]
    calc (u : ℝ) ^ 2 = (u2 : ℝ) * (2 : ℝ) ^ 384 + (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := hcast
      _ ≤ 104 * ((2 : ℝ) ^ 384) ^ 2 + ((2 : ℝ) ^ 384) ^ 2 := add_le_add hmul (hrR.le.trans hP_sq)
      _ = 105 * ((2 : ℝ) ^ 384) ^ 2 := by ring
      _ ≤ 121 * ((2 : ℝ) ^ 384) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have heq : (u : ℝ) / (2 : ℝ) ^ 384 = (sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ) := by
    dsimp only [u]; push_cast; field_simp
  rw [← heq]
  have hsq : |(u : ℝ) / (2 : ℝ) ^ 384| ^ 2 ≤ (11 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [h2]
  nlinarith only [hsq, abs_nonneg ((u : ℝ) / (2 : ℝ) ^ 384)]

/-- Tight `FPEnumArithOk` supporting **`D < 2^700`** (`109` bits headroom in `fpTerm < 2^895`). -/
theorem step0_fpEnumArithOk_tight {MU : Nat → Nat → Int} {D : Nat → Int}
    {a q : Nat} {aBound : Nat → Nat}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28)
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hD_lb : ∀ r < q, (2 : ℝ) ^ 300 ≤ (D (a + r) : ℝ))
    (hD_ub : ∀ r < q, D (a + r) < (2 : Int) ^ 700)
    (hMU_le : ∀ i < q, ∀ j < i,
      (|MU (a + i) (a + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384)
    (haBound_lt : ∀ r < q, aBound r < 10100)
    (hRtop_le : ∀ r < q,
      Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000) :
    FPEnumArithOk MU D a q aBound := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hrem0_le_Rtop : (fpRem0 (D a) : ℝ) ≤ fpRTop 384 D a q := by
    unfold fpRTop fpPadRem
    have hnn : 0 ≤ ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j)) :=
      Finset.sum_nonneg fun j hj => by
        unfold fpDelta
        have hp : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
        positivity
    linarith only [hnn]
  have hrem0_div : ∀ r < q, (fpRem0 (D a) : ℝ) ≤ 103 * (D (a + r) : ℝ) := fun r hr => by
    have hDr : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    have ha : (aBound r : ℝ) / 1000 ≤ 101 / 10 := by
      have : (aBound r : ℝ) ≤ 10100 := by exact_mod_cast (haBound_lt r hr).le
      linarith only [this]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hRtop_le r hr).trans ha) 2
    have hRtop_nn : 0 ≤ fpRTop 384 D a q := by
      have hDa : (0 : Int) ≤ D a := by have h0 := hD_pos 0 (by omega); rw [Nat.add_zero] at h0; exact h0.le
      have hrm : (0 : ℝ) ≤ (fpRem0 (D a) : ℝ) := by
        unfold fpRem0; exact_mod_cast (by
          have := Int.ediv_nonneg (show 0 ≤ 1001 * D a by omega) (by decide : (0 : Int) ≤ 1000); omega : 0 ≤ (1001 * D a) / 1000 + 1)
      exact hrm.trans hrem0_le_Rtop
    rw [Real.sq_sqrt (div_nonneg hRtop_nn hDr.le)] at hsq
    exact (div_le_iff₀ hDr).mp ((div_le_div_of_nonneg_right hrem0_le_Rtop hDr.le).trans (hsq.trans (by norm_num)))
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895 := by
    have hDa_p : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
    have hDa_ub : (D a : ℝ) < (2 : ℝ) ^ 700 := by
      have h0 : D a < (2 : Int) ^ 700 := by simpa only [Nat.add_zero] using hD_ub 0 (by omega)
      have h0R : (D a : ℝ) < (((2 : Int) ^ 700 : Int) : ℝ) := Int.cast_lt.mpr h0
      rwa [Int.cast_pow, Int.cast_ofNat] at h0R
    have h1 := hrem0_div 0 (by omega); rw [Nat.add_zero] at h1
    have hR : (fpRem0 (D a) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      calc (fpRem0 (D a) : ℝ) ≤ 103 * (D a : ℝ) := h1
        _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 700 := mul_lt_mul'' (by norm_num) hDa_ub (by norm_num) (by exact_mod_cast hDa_p.le)
        _ = (2 : ℝ) ^ 707 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 895 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact Int.cast_lt.mp hR
  have hq128_lt : ∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
      fpQ128 rem (D (a + r)) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 125 := fun r hr rem hrem_p hrem_le => by
    have hDr_p : (0 : Int) < D (a + r) := hD_pos r hr
    have hrem_103 : rem ≤ 103 * D (a + r) := by
      exact_mod_cast (by exact_mod_cast hrem_le : (rem : ℝ) ≤ (fpRem0 (D a) : ℝ)).trans (hrem0_div r hr)
    have hdiv_le : (rem * (2 : Int) ^ 128) / D (a + r) ≤ 103 * (2 : Int) ^ 128 :=
      (Int.ediv_le_iff_le_mul hDr_p).mpr (by
        have : rem * (2 : Int) ^ 128 ≤ 103 * (2 : Int) ^ 128 * D (a + r) :=
          (mul_le_mul_of_nonneg_right hrem_103 (pow_nonneg (by decide) _)).trans_eq (by ring)
        linarith only [this, hDr_p])
    have hq_lt : fpQ128 rem (D (a + r)) < 2 ^ 136 := by
      unfold fpQ128
      have h1 : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat ≤ 103 * 2 ^ 128 := by
        have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
          Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_p.le
        exact_mod_cast (show (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) ≤ 103 * (2 : Int) ^ 128 by
          rw [Int.toNat_of_nonneg hnn]; exact hdiv_le)
      have h2 : 103 * 2 ^ 128 + 1 < 2 ^ 136 := by decide
      omega
    have hrad_lt : fpRad64 rem (D (a + r)) < (2 : Int) ^ 125 := by
      unfold fpRad64
      have hsq_lt : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 68 := by
        by_contra hge
        have h1 := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
        have h2 := Nat.sqrt_le (fpQ128 rem (D (a + r)))
        have h3 : 2 ^ 68 * 2 ^ 68 = 2 ^ 136 := by rw [← pow_add]
        omega
      have hZ : (Nat.sqrt (fpQ128 rem (D (a + r))) : Int) + 1 < (2 : Int) ^ 69 := by
        have hlt : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ 69 := by
          have : 2 ^ 68 < 2 ^ 69 := by decide
          omega
        exact_mod_cast hlt
      exact hZ.trans (pow_lt_pow_right₀ (by decide) (by decide))
    exact ⟨hq_lt.trans (pow_lt_pow_right₀ (by decide) (by decide)), hrad_lt⟩
  refine {
    hD_pos := hD_pos
    hrem0_lt := hrem0_lt
    hRtop_pos := by
      have hDa : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
      have : (0 : ℝ) < (fpRem0 (D a) : ℝ) := by unfold fpRem0; exact_mod_cast (by omega : 0 < (1001 * D a) / 1000 + 1)
      linarith only [this, hrem0_le_Rtop]
    haBound_ok := hRtop_le
    hq128_lt := hq128_lt
    htail_ok := fun r hr x rem hrem_p hrem_eq => by
      have htail_le : ∀ t, r < t → t < q → fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpRem0 (D a) := fun t hrt htq => by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (r + 1) q, fpTerm 384 (D (a + j)) (fpSj MU a j q x) (x j) :=
          Finset.sum_nonneg fun j hj => fsw_fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2).le
        have hsingle : fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpTailRho 384 MU D a (r + 1) q x := by
          unfold fpTailRho
          exact Finset.single_le_sum (fun j hj => fsw_fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2).le)
            (Finset.mem_Ico.mpr ⟨by omega, htq⟩)
        omega
      have hx_real : ∀ d, ∀ t, r < t → t < q → q - 1 - t = d →
          |(x t : ℝ)| ≤ 11 * (5 / 2 : ℝ) ^ d := by
        intro d; induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro t hrt htq hd
          have hsj_le : |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384| ≤ 11 * (5 / 2 : ℝ) ^ d * (503 / 997 : ℝ) := by
            unfold fpSj; rw [Int.cast_sum, Finset.sum_div]
            calc _ ≤ ∑ u ∈ Finset.Ico (t + 1) q, |((x u * MU (a + u) (a + t) : Int) : ℝ) / (2 : ℝ) ^ 384| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ u ∈ Finset.Ico (t + 1) q, (11 * (5 / 2 : ℝ) ^ (q - 1 - u)) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - t - 1)) :=
                  Finset.sum_le_sum fun u hu => by
                    have ⟨htu, huq⟩ := Finset.mem_Ico.mp hu
                    rw [abs_div, abs_of_pos hP_pos, Int.cast_mul, abs_mul, mul_div_assoc]
                    exact mul_le_mul (ih (q - 1 - u) (by omega) u (by omega) huq rfl)
                      ((div_le_iff₀ hP_pos).mpr (hMU_le u huq t (by omega))) (by positivity) (by positivity)
              _ = 11 * (5 / 2 : ℝ) ^ d * ∑ s ∈ Finset.range d, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun u _ => u - t - 1)
                    (fun u hu => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hu; omega))
                    (fun u1 hu1 u2 hu2 h => by have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega)
                    (fun s hs => ⟨t + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
                    (fun u hu => by
                      have ⟨htu, huq⟩ := Finset.mem_Ico.mp hu
                      have hexp : d = (q - 1 - u) + ((u - t - 1) + 1) := by omega
                      rw [hexp, pow_add]; field_simp)
              _ ≤ 11 * (5 / 2 : ℝ) ^ d * (503 / 997 : ℝ) := mul_le_mul_of_nonneg_left (fsw_tail_geom d) (by positivity)
          have hu11 := fsw_u_abs_le_11 (hD_lb t htq) (hrem0_div t htq) (htail_le t hrt htq)
          have htri := abs_sub ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384 + (x t : ℝ)) ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384)
          rw [add_sub_cancel_left] at htri
          by_cases hd0 : d = 0
          · subst hd0
            have hsj0 : fpSj MU a t q x = 0 := Finset.sum_eq_zero fun u hu => by have := Finset.mem_Ico.mp hu; omega
            rw [hsj0, Int.cast_zero, zero_div, zero_add] at hu11; simpa only [pow_zero, mul_one] using hu11
          · have h25 : (1 : ℝ) ≤ (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ d := by
              calc (1 : ℝ) = (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ 1 := by norm_num
                _ ≤ (2 / 5 : ℝ) * (5 / 2 : ℝ) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
            linarith only [htri, hu11, hsj_le, h25]
      have hx_40 : ∀ t, r < t → t < q → |(x t : ℝ)| < (2 : ℝ) ^ 40 := fun t hrt htq =>
        ((hx_real (q - 1 - t) t hrt htq rfl).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : q - 1 - t ≤ 27)) (by norm_num))).trans_lt fsw_11_pow_5_2_27
      have hx_62 : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < (2 : Int) ^ 62 := fun t hrt htq => by
        have hlt : |(x t : ℝ)| < (((2 : Int) ^ 62 : Int) : ℝ) := by
          rw [Int.cast_pow, Int.cast_ofNat]; exact (hx_40 t hrt htq).trans (pow_lt_pow_right₀ (by norm_num) (by decide))
        have ⟨hl, hr'⟩ := abs_lt.mp hlt
        exact ⟨(Int.cast_lt (R := ℝ).mp (by rwa [Int.cast_neg])).le, Int.cast_lt (R := ℝ).mp hr'⟩
      have hsj_part_40 : ∀ m, r + 1 ≤ m → m ≤ q →
          |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| < (2 : ℝ) ^ 40 := fun m hrm hmq => by
        have h1 : |∑ u ∈ Finset.Ico (r + 1) m, ((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| ≤
            11 * (5 / 2 : ℝ) ^ (q - 1 - r) * (503 / 997 : ℝ) := by
          calc _ ≤ ∑ u ∈ Finset.Ico (r + 1) m, |((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u ∈ Finset.Ico (r + 1) q, |((x u * MU (a + u) (a + r) : Int) : ℝ) / (2 : ℝ) ^ 384| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hmq) fun _ _ _ => abs_nonneg _
            _ ≤ ∑ u ∈ Finset.Ico (r + 1) q, (11 * (5 / 2 : ℝ) ^ (q - 1 - u)) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (u - r - 1)) :=
                Finset.sum_le_sum fun u hu => by
                  have ⟨hru, huq⟩ := Finset.mem_Ico.mp hu
                  rw [abs_div, abs_of_pos hP_pos, Int.cast_mul, abs_mul, mul_div_assoc]
                  exact mul_le_mul (hx_real (q - 1 - u) u (by omega) huq rfl)
                    ((div_le_iff₀ hP_pos).mpr (hMU_le u huq r (by omega))) (by positivity) (by positivity)
            _ = 11 * (5 / 2 : ℝ) ^ (q - 1 - r) * ∑ s ∈ Finset.range (q - 1 - r), (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun u _ => u - r - 1)
                  (fun u hu => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hu; omega))
                  (fun u1 hu1 u2 hu2 h => by have := Finset.mem_Ico.mp hu1; have := Finset.mem_Ico.mp hu2; omega)
                  (fun s hs => ⟨r + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩, by omega⟩)
                  (fun u hu => by
                    have ⟨hru, huq⟩ := Finset.mem_Ico.mp hu
                    have hexp : q - 1 - r = (q - 1 - u) + ((u - r - 1) + 1) := by omega
                    rw [hexp, pow_add]; field_simp)
            _ ≤ 11 * (5 / 2 : ℝ) ^ (q - 1 - r) * (503 / 997 : ℝ) := mul_le_mul_of_nonneg_left (fsw_tail_geom _) (by positivity)
        have h2 : (5 / 2 : ℝ) ^ (q - 1 - r) ≤ (5 / 2 : ℝ) ^ 27 := pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ 11 * (5 / 2 : ℝ) ^ 27 * (503 / 997 : ℝ) := h1.trans (by nlinarith only [h2])
          _ ≤ 11 * (5 / 2 : ℝ) ^ 27 := mul_le_of_le_one_right (by positivity) (by norm_num)
          _ < (2 : ℝ) ^ 40 := fsw_11_pow_5_2_27
      have hpart_895 : ∀ m, r + 1 ≤ m → m ≤ q → |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < (2 : Int) ^ 895 := fun m hrm hmq => by
        have h1 := hsj_part_40 m hrm hmq
        rw [← Finset.sum_div, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos] at h1
        have hR : ((|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : Int) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
          rw [Int.cast_abs, Int.cast_sum, Int.cast_pow, Int.cast_ofNat]
          exact h1.trans_le (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide))
        exact Int.cast_lt.mp hR
      have hsj_lt_424 : |(fpSj MU a r q x : ℝ)| < (2 : ℝ) ^ 424 := by
        have h1 := hsj_part_40 q (by omega) le_rfl
        rw [← Finset.sum_div, abs_div, abs_of_pos hP_pos, div_lt_iff₀ hP_pos] at h1
        calc |(fpSj MU a r q x : ℝ)| = |∑ u ∈ Finset.Ico (r + 1) q, ((x u * MU (a + u) (a + r) : Int) : ℝ)| := by unfold fpSj; rw [Int.cast_sum]
          _ < (2 : ℝ) ^ 40 * (2 : ℝ) ^ 384 := h1
          _ = (2 : ℝ) ^ 424 := by rw [← pow_add]
      have hsj_Z : |fpSj MU a r q x| < (2 : Int) ^ 424 := by
        exact Int.cast_lt.mp (by rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact hsj_lt_424 : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ))
      have hsj64_105 : |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 105 := by
        unfold fpSj64
        have h320_p : (0 : Int) < (2 : Int) ^ (384 - 64) := pow_pos (by decide) _
        have hpow : (2 : Int) ^ 424 ≤ ((2 : Int) ^ 105 - 1) * (2 : Int) ^ (384 - 64) := by decide
        have hab := abs_lt.mp hsj_Z
        exact abs_lt.mpr
          ⟨by have := (Int.le_ediv_iff_mul_le h320_p).mpr (by linarith only [hab.1, hpow] : -((2 : Int) ^ 105 - 1) * (2 : Int) ^ (384 - 64) ≤ fpSj MU a r q x); linarith only [this],
           (Int.ediv_lt_iff_lt_mul h320_p).mpr (by
             have hlt : (2 : Int) ^ 424 < (2 : Int) ^ 105 * (2 : Int) ^ (384 - 64) := by decide
             linarith only [hab.2, hlt])⟩
      have hrem_le : rem ≤ fpRem0 (D a) := by
        have hsum_nn : (0 : Int) ≤ ∑ j ∈ Finset.Ico (r + 1) q, fpTerm 384 (D (a + j)) (fpSj MU a j q x) (x j) :=
          Finset.sum_nonneg fun j hj => fsw_fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2).le
        unfold fpTailRho at hrem_eq
        linarith only [hrem_eq, hsum_nn]
      have hrad_69 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 69 := by
        have hDr_p := hD_pos r hr
        have hrem_103 : rem ≤ 103 * D (a + r) := by exact_mod_cast (by exact_mod_cast hrem_le : (rem : ℝ) ≤ (fpRem0 (D a) : ℝ)).trans (hrem0_div r hr)
        have hd : (rem * (2 : Int) ^ 128) / D (a + r) ≤ 103 * (2 : Int) ^ 128 :=
          (Int.ediv_le_iff_le_mul hDr_p).mpr (by
            have : rem * (2 : Int) ^ 128 ≤ 103 * (2 : Int) ^ 128 * D (a + r) :=
              (mul_le_mul_of_nonneg_right hrem_103 (pow_nonneg (by decide) _)).trans_eq (by ring)
            linarith only [this, hDr_p])
        have hq_lt : fpQ128 rem (D (a + r)) < 2 ^ 136 := by
          unfold fpQ128
          have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
          Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_p.le
          have h1 : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat ≤ 103 * 2 ^ 128 := by
            exact_mod_cast (show (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) ≤ 103 * (2 : Int) ^ 128 by
              rw [Int.toNat_of_nonneg hnn]; exact hd)
          have h2 : 103 * 2 ^ 128 + 1 < 2 ^ 136 := by decide
          omega
        unfold fpRad64
        have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 68 := by
          by_contra hge
          have h1 := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
          have h2 := Nat.sqrt_le (fpQ128 rem (D (a + r)))
          have h3 : 2 ^ 68 * 2 ^ 68 = 2 ^ 136 := by rw [← pow_add]
          omega
        have hlt : Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ 69 := by
          have : 2 ^ 68 < 2 ^ 69 := by decide
          omega
        exact_mod_cast hlt
      have hrad_nn : 0 ≤ fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
      have hlo_ge : -(2 ^ 42 : Int) ≤ fpLo 384 (D (a + r)) rem (fpSj MU a r q x) := by
        unfold fpLo; have hab := abs_lt.mp hsj64_105
        have hpow : (2 : Int) ^ 105 + (2 : Int) ^ 69 + 1 ≤ (2 : Int) ^ 42 * (2 : Int) ^ 64 := by decide
        exact (Int.le_ediv_iff_mul_le h64_pos).mpr (by rw [neg_mul]; linarith only [hab.2, hrad_69, hpow])
      have hhi_lt : fpHi 384 (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 42 := by
        unfold fpHi; have hab := abs_lt.mp hsj64_105
        have hpow : (2 : Int) ^ 105 + (2 : Int) ^ 69 < ((2 : Int) ^ 42 - 1) * (2 : Int) ^ 64 := by decide
        have hneg : -fpSj64 384 (fpSj MU a r q x) < (2 : Int) ^ 105 := by linarith only [hab.1]
        have hnum : -fpSj64 384 (fpSj MU a r q x) + fpRad64 rem (D (a + r)) < ((2 : Int) ^ 42 - 1) * (2 : Int) ^ 64 := by
          linarith only [hneg, hrad_69, hpow]
        have h1 : (-fpSj64 384 (fpSj MU a r q x) + fpRad64 rem (D (a + r))) / (2 : Int) ^ 64 < (2 : Int) ^ 42 - 1 :=
          (Int.ediv_lt_iff_lt_mul h64_pos).mpr hnum
        omega
      have h42_62 : (2 : Int) ^ 42 ≤ (2 : Int) ^ 62 := pow_le_pow_right₀ (by decide) (by decide)
      refine ⟨hx_62, hpart_895, hsj64_105.trans (pow_lt_pow_right₀ (by decide) (by decide)),
        ⟨by linarith only [hlo_ge, h42_62], by linarith only [hhi_lt, h42_62]⟩,
        fun xr hxl hxh => ?_⟩
      have hxr_abs : |xr| ≤ (2 : Int) ^ 42 := abs_le.mpr ⟨by omega, by omega⟩
      have hu_427 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| < (2 : Int) ^ 427 := by
        have h1 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| ≤ |fpSj MU a r q x| + |xr| * (2 : Int) ^ 384 :=
          (abs_add_le _ _).trans (add_le_add le_rfl (by rw [abs_mul, abs_of_pos hP2_pos]))
        have h2 := mul_le_mul_of_nonneg_right hxr_abs hP2_pos.le
        have h3 : (2 : Int) ^ 424 + (2 : Int) ^ 42 * (2 : Int) ^ 384 ≤ (2 : Int) ^ 427 := by decide
        exact lt_of_lt_of_le (lt_of_le_of_lt h1 (add_lt_add_of_lt_of_le hsj_Z h2)) h3
      set u := fpSj MU a r q x + xr * (2 : Int) ^ 384
      have hu2_lt : (u * u) / (2 : Int) ^ 384 < (2 : Int) ^ 470 := by
        refine (Int.ediv_lt_iff_lt_mul hP2_pos).mpr ?_
        have hsq : u * u < (2 : Int) ^ 427 * (2 : Int) ^ 427 := by
          have := mul_lt_mul'' hu_427 hu_427 (abs_nonneg u) (abs_nonneg u)
          rwa [← sq, sq_abs, sq] at this
        exact hsq.trans_le (by rw [← pow_add, ← pow_add])
      have hterm_lt : fpTerm 384 (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 895 := by
        unfold fpTerm
        refine (Int.ediv_lt_iff_lt_mul hP2_pos).mpr ?_
        calc (u * u) / (2 : Int) ^ 384 * D (a + r)
            < (2 : Int) ^ 470 * (2 : Int) ^ 700 := mul_lt_mul'' hu2_lt (hD_ub r hr) (Int.ediv_nonneg (mul_self_nonneg _) hP2_pos.le) (hD_pos r hr).le
          _ ≤ (2 : Int) ^ 895 * (2 : Int) ^ 384 := by decide
      exact ⟨hu_427.trans (pow_lt_pow_right₀ (by decide) (by decide)),
        hu2_lt.trans (pow_lt_pow_right₀ (by decide) (by decide)), hterm_lt⟩
  }

-- =====================================================================
-- Section 5: Tight Dual Relative-Error Bound (`gsSqQ ≤ 2^302`, `η = 1/1001`)
-- =====================================================================

/-- **Tight Uniform Dual Relative-Error Bound (`η = 1/1001`)** for `FPCholeskyInvTight`,
`G_hi ≤ 2^50`, **`gsSqQ ≤ 2^302`**, `gsSqQ ≥ 2^{-50}`, `hgs_ratQ` (`28 / 2^16 ≤ 1 / 1001`). -/
theorem step0_dual_rho_rel_tight {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvTight B MU D (a + q) 384 0 (136 / 100) G)
    (hG_le : G k ≤ (2 : ℚ) ^ 50)
    (hgs_hi : gsSqQ B (a + (q - 1)) (by omega) ≤ (2 : ℚ) ^ 302)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + r) (by omega))
    (hgs_ratQ : ∀ l r (hl : l ≤ r) (hr : r < q),
      gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + r) (by omega))
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hnz : ∃ t < q, x t ≠ 0) :
    let ySq := ∑ c : Fin k, dualVecOfU B a q haq (fun r => (x (q - 1 - r) : ℝ)) c ^ 2
    ((1000 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) ≤
      (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384) ∧
    ((fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 ≤
      (1002 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq)) := by
  intro ySq
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hPQ_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hGk : G k ≤ (2 : ℚ) ^ 50 := hG_le
  set eps8 : ℝ := ((G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384 : ℚ) : ℝ)
  have heps_le : eps8 ≤ (1 : ℝ) / (2 : ℝ) ^ 139 := by
    have hQ : G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384 ≤ (1 : ℚ) / (2 : ℚ) ^ 139 := by
      rw [div_le_div_iff₀ hPQ_pos (by positivity)]
      have h37 : (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 195 :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (37 / 10 : ℚ) ≤ 8) k).trans
          ((pow_le_pow_right₀ (by norm_num) hk65).trans_eq (by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]))
      calc G k * (37 / 10 : ℚ) ^ k * (2 : ℚ) ^ 139
          ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 195 * (2 : ℚ) ^ 139 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hGk h37 (by positivity) (by positivity)) (by positivity)
        _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add, ← pow_add]
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [eps8, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using hR
  have heps_nn : 0 ≤ eps8 := Rat.cast_nonneg.mpr (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hPQ_pos.le)
  have hgs_pos : ∀ r (hr : r < q), 0 < gsSq (rowToCol B) (a + r) := fun r hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    exact_mod_cast (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have hgs_lb_R : ∀ r (hr : r < q), (1 : ℝ) / (2 : ℝ) ^ 50 ≤ gsSq (rowToCol B) (a + r) := fun r hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    have hR := (Rat.cast_le (K := ℝ)).mpr (hgs_lb r hr)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hR
  have hgs_rat : ∀ l r (hl : l ≤ r) (hr : r < q), gsSq (rowToCol B) (a + l) ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) := fun l r hl hr => by
    rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega), gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
    exact_mod_cast hgs_ratQ l r hl hr
  have hmu502 := step0_mu_le_502_1000_tight haq hchol
  have hLhat_le : ∀ i < q, ∀ j < i, (|fpDualLInv 384 MU a i j| : ℝ) / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 16 := fun i hi j hj => by
    rw [div_le_iff₀ hP_pos]
    have h1 := step0_dualLInv_le_503 hq28 hmu502 i hi j hj
    have hp : (1503 / 1000 : ℝ) ^ (i - j - 1) ≤ (1503 / 1000 : ℝ) ^ 26 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans (by norm_num)) hP_pos.le)
  let u : Nat → ℝ := fun r => (x (q - 1 - r) : ℝ)
  let L : Nat → Nat → ℝ := fun i j => if h : i < q ∧ j < q then (gsMuQ B (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let L_hat : Nat → Nat → ℝ := fun i j => (fpDualLInv 384 MU a i j : ℝ) / (2 : ℝ) ^ 384
  let w : Nat → ℝ := fwdSub L u
  let w_hat : Nat → ℝ := fun i => u i + ∑ j ∈ Finset.range i, L_hat i j * u j
  have hySq_eq : ySq = ∑ r ∈ Finset.range q, w r ^ 2 / gsSq (rowToCol B) (a + r) :=
    dualVecOfU_normSq haq hchol.hdet u
  have hS_ne : ((Finset.range q).filter (fun r => u r ≠ 0)).Nonempty := by
    obtain ⟨t, htq, htx⟩ := hnz
    exact ⟨q - 1 - t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      dsimp only [u]; rw [show q - 1 - (q - 1 - t) = t by omega]; exact_mod_cast htx⟩⟩
  set S_u := (Finset.range q).filter (fun r => u r ≠ 0)
  set rmin := S_u.min' hS_ne
  have hrm_mem : rmin ∈ S_u := Finset.min'_mem S_u hS_ne
  have hrm_q : rmin < q := Finset.mem_range.mp (Finset.mem_filter.mp hrm_mem).1
  have hrm_nz : x (q - 1 - rmin) ≠ 0 := by
    have h := (Finset.mem_filter.mp hrm_mem).2; dsimp only [u] at h; exact_mod_cast h
  have hw_lt_zero : ∀ j < rmin, w j = 0 := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm; have hspec := fwdSub_spec L u j
      have huj : u j = 0 := by
        by_contra hne
        have := Finset.min'_le S_u j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩); omega
      rw [huj, Finset.sum_eq_zero fun t ht => by change L j t * w t = 0; rw [ih t (Finset.mem_range.mp ht) (by have := Finset.mem_range.mp ht; omega), mul_zero], add_zero] at hspec
      exact hspec
  have hw_rm_sq : (1 : ℝ) ≤ w rmin ^ 2 := by
    have hspec := fwdSub_spec L u rmin
    rw [Finset.sum_eq_zero fun t ht => by change L rmin t * w t = 0; rw [hw_lt_zero t (Finset.mem_range.mp ht), mul_zero], add_zero] at hspec
    change w rmin = u rmin at hspec; rw [hspec]; dsimp only [u]
    exact_mod_cast (by have := Int.one_le_abs hrm_nz; nlinarith only [this, sq_abs (x (q - 1 - rmin))] : (1 : Int) ≤ x (q - 1 - rmin) ^ 2)
  have hy_lb : (1 : ℝ) ≤ (2 : ℝ) ^ 13 * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    have hsingle : w rmin ^ 2 / gsSq (rowToCol B) (a + rmin) ≤ ySq := by
      rw [hySq_eq]; exact Finset.single_le_sum (fun r hr => div_nonneg (sq_nonneg _) (hgs_pos r (Finset.mem_range.mp hr)).le) (Finset.mem_range.mpr hrm_q)
    have h1 := (div_le_div_of_nonneg_right hw_rm_sq (hgs_pos rmin hrm_q).le).trans hsingle
    have h3 : (1 : ℝ) ≤ gsSq (rowToCol B) (a + rmin) * ySq := ((div_le_iff₀ (hgs_pos rmin hrm_q)).mp h1).trans_eq (mul_comm _ _)
    exact h3.trans ((mul_le_mul_of_nonneg_right (hgs_rat rmin (q - 1) (by omega) (by omega)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (by ring))
  have hQ_pos : 0 < gsSq (rowToCol B) (a + (q - 1)) * ySq := by nlinarith only [hy_lb]
  have hmu_err : ∀ i < q, ∀ j < i, |(MU (a + i) (a + j) : ℝ) / (2 : ℝ) ^ 384 - L i j| ≤ 4 * eps8 := fun i hi j hj => by
    dsimp only [L]; rw [dite_eq_left ⟨hi, by omega⟩]
    have hmul : G (a + j) * (37 / 10 : ℚ) ^ (a + j) ≤ G k * (37 / 10 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_le (a + j) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hQ : |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega)| ≤
        4 * (G k * (37 / 10 : ℚ) ^ k / (2 : ℚ) ^ 384) :=
      (hchol.hMU_err (a + i) (a + j) (by omega) (by omega)).trans
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmul hPQ_pos.le) (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hPQ_pos.le)))
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [eps8, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hR
  set δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ 114
  have hw_err_sq : ∀ r < q, (w_hat r - w r) ^ 2 / gsSq (rowToCol B) (a + r) ≤ (1 : ℝ) / (2 : ℝ) ^ 210 * ySq := fun r hr => by
    have hid := dual_perturbation_identity L_hat L u r
    have hcoef : ∀ l < r, |L_hat r l + L r l + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * L t l| ≤ δ := fun l hl => by
      have hres := fpDualLInv_residual (FP_P := 384) (DBKZ_K := q) (MU := MU) (a := a) hr hl
      have hdiff_eq : (L_hat r l + L r l + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * L t l) =
          (L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)) +
          (L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384) +
          ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hdiff_eq]
      have h1 := abs_add_le
        ((L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 +
            ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)) +
          (L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384))
        (∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384))
      have h2 := abs_add_le (L_hat r l + (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384 + ∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * ((MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384))
        (L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384)
      have hm0 : |L r l - (MU (a + r) (a + l) : ℝ) / (2 : ℝ) ^ 384| ≤ 4 * eps8 := by rw [abs_sub_comm]; exact hmu_err r hr l hl
      have hs0 : |∑ t ∈ Finset.Ico (l + 1) r, L_hat r t * (L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384)| ≤ 28 * (2 : ℝ) ^ 16 * (4 * eps8) := by
        calc _ ≤ ∑ t ∈ Finset.Ico (l + 1) r, |L_hat r t| * |L t l - (MU (a + t) (a + l) : ℝ) / (2 : ℝ) ^ 384| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (abs_mul _ _).le)
          _ ≤ ∑ _t ∈ Finset.Ico (l + 1) r, (2 : ℝ) ^ 16 * (4 * eps8) :=
              Finset.sum_le_sum fun t ht => by
                have ⟨_, h2t⟩ := Finset.mem_Ico.mp ht
                exact mul_le_mul (by dsimp only [L_hat]; rw [abs_div, abs_of_pos hP_pos]; exact hLhat_le r hr t h2t)
                  (by rw [abs_sub_comm]; exact hmu_err t (by omega) l (by omega)) (abs_nonneg _) (by positivity)
          _ = ((r - (l + 1) : Nat) : ℝ) * ((2 : ℝ) ^ 16 * (4 * eps8)) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ 28 * (2 : ℝ) ^ 16 * (4 * eps8) := by
              have hc : ((r - (l + 1) : Nat) : ℝ) ≤ 28 := by exact_mod_cast (by omega : r - (l + 1) ≤ 28)
              nlinarith only [hc, heps_nn]
      have hres_le : (q : ℝ) / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 139 := by
        refine (div_le_div_of_nonneg_right (by exact_mod_cast hq28 : (q : ℝ) ≤ 28) hP_pos.le).trans ?_
        rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 245 * (2 : ℝ) ^ 139 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by positivity)]
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right
          ((by norm_num : (28 : ℝ) ≤ (2 : ℝ) ^ 5).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 5 ≤ 245)))
          (by positivity)
      linarith only [h1, h2, hres, hm0, hs0, hres_le, heps_le,
        (by dsimp only [δ]; norm_num : (1 : ℝ) / (2 : ℝ) ^ 139 + 4 * (1 / (2 : ℝ) ^ 139) + 28 * (2 : ℝ) ^ 16 * (4 * (1 / (2 : ℝ) ^ 139)) ≤ δ)]
    have habs : |w_hat r - w r| ≤ δ * ∑ l ∈ Finset.range r, |w l| := by
      dsimp only [w_hat, w, L_hat] at hid ⊢; rw [hid, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcoef l (Finset.mem_range.mp hl)) (abs_nonneg _))
    have hcs_l : (∑ l ∈ Finset.range r, |w l|) ^ 2 ≤ (r : ℝ) * ∑ l ∈ Finset.range r, w l ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range r) (fun _ => (1 : ℝ)) (fun l => |w l|)
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sq_abs] using h
    have hsum_w : ∑ l ∈ Finset.range r, w l ^ 2 ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq := by
      calc _ = ∑ l ∈ Finset.range r, gsSq (rowToCol B) (a + l) * (w l ^ 2 / gsSq (rowToCol B) (a + l)) :=
              Finset.sum_congr rfl fun l hl => by field_simp [(hgs_pos l (by have := Finset.mem_range.mp hl; omega)).ne']
        _ ≤ ∑ l ∈ Finset.range r, ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r)) * (w l ^ 2 / gsSq (rowToCol B) (a + l)) :=
              Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hgs_rat l r (Finset.mem_range.mp hl).le hr)
                (div_nonneg (sq_nonneg _) (hgs_pos l (by have := Finset.mem_range.mp hl; omega)).le)
        _ = (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ∑ l ∈ Finset.range r, w l ^ 2 / gsSq (rowToCol B) (a + l) := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hgs_pos r hr).le)
              rw [hySq_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr.le)
                fun j hj _ => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le
    have hsq1 : (w_hat r - w r) ^ 2 ≤ δ ^ 2 * ((28 : ℝ) * ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq)) := by
      have h0 : (w_hat r - w r) ^ 2 ≤ (δ * ∑ l ∈ Finset.range r, |w l|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hcs2 := hcs_l.trans (mul_le_mul (by exact_mod_cast (by omega : r ≤ 28) : (r : ℝ) ≤ 28) hsum_w (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
      exact h0.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _))
    have hdiv := div_le_div_of_nonneg_right hsq1 (hgs_pos r hr).le
    have heq : δ ^ 2 * (28 * ((2 : ℝ) ^ 13 * gsSq (rowToCol B) (a + r) * ySq)) / gsSq (rowToCol B) (a + r) =
        (δ ^ 2 * 28 * (2 : ℝ) ^ 13) * ySq := by field_simp [(hgs_pos r hr).ne']
    rw [heq] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right (by dsimp only [δ]; norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hterm_err : ∀ r' ∈ Finset.range q,
      |(fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
        gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r')))| ≤
      (1 : ℝ) / (2 : ℝ) ^ 16 * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    intro r' hr'_mem
    have hr' : r' < q := Finset.mem_range.mp hr'_mem
    set r := q - 1 - r'
    have hr : r < q := by omega
    have hu_eq : (x r' : ℝ) + (fpSj (fpDualMU 384 q MU a) 0 r' q x : ℝ) / (2 : ℝ) ^ 384 = w_hat r := by
      dsimp only [w_hat, u, fpSj]; rw [show q - 1 - r = r' by omega, Int.cast_sum, Finset.sum_div]; congr 1
      refine Finset.sum_bij (fun t' _ => q - 1 - t')
        (fun t' ht' => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp ht'; omega))
        (fun t1 ht1 t2 ht2 h => by have := Finset.mem_Ico.mp ht1; have := Finset.mem_Ico.mp ht2; omega)
        (fun j hj => ⟨q - 1 - j, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩, by have := Finset.mem_range.mp hj; omega⟩)
        (fun t' ht' => by dsimp only [fpDualMU, L_hat]; rw [Nat.zero_add, Nat.zero_add, show q - 1 - (q - 1 - t') = t' by have := Finset.mem_Ico.mp ht'; omega, Int.cast_mul]; ring)
    have hD_err_fn : ∀ s (hs : s < q), |(D (a + s) : ℝ) / (2 : ℝ) ^ 384 - gsSq (rowToCol B) (a + s)| ≤ eps8 * gsSq (rowToCol B) (a + s) := fun s hs => by
      rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
      have h1 := hchol.hD_err (a + s) (by omega); rw [gsSqS_zero] at h1
      have hmul : G (a + s) * (37 / 10 : ℚ) ^ (a + s) ≤ G k * (37 / 10 : ℚ) ^ k :=
        mul_le_mul (hchol.hG_le (a + s) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol.hG_ge1 k])
      have hQ := h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hPQ_pos.le) (bStar_props B hchol.hdet (a + s) (by omega)).2.1.le)
      have hR := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [eps8, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hR
    have hD_last_err := hD_err_fn (q - 1) (by omega); have hD_r_err := hD_err_fn r hr
    set Dq := (D (a + (q - 1)) : ℝ) / (2 : ℝ) ^ 384; set Dr := (D (a + r) : ℝ) / (2 : ℝ) ^ 384
    set gq := gsSq (rowToCol B) (a + (q - 1)); set gr := gsSq (rowToCol B) (a + r)
    have hgq_p : 0 < gq := hgs_pos (q - 1) (by omega); have hgr_p : 0 < gr := hgs_pos r hr
    have hDr_p : 0 < Dr := div_pos (by exact_mod_cast hD_pos r hr) hP_pos
    have hDdual_pos : 0 ≤ (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 := by
      unfold fpDualD; exact div_nonneg (by exact_mod_cast Int.ediv_nonneg (mul_nonneg (hD_pos (q - 1) (by omega)).le hP2_pos.le) (hD_pos (q - 1 - r') (by omega)).le) hP_pos.le
    have hDdual_div : |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - Dq / Dr| ≤ 1 / (2 : ℝ) ^ 384 := by
      unfold fpDualD; set num := D (a + (q - 1)) * (2 : Int) ^ 384; set den := D (a + r)
      have hden_p : (0 : Int) < den := hD_pos r hr
      have hcast : (num : ℝ) = (den : ℝ) * ((num / den : Int) : ℝ) + ((num % den : Int) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod num den).symm
      have hnum_eq : (num : ℝ) / ((den : ℝ) * (2 : ℝ) ^ 384) = Dq / Dr := by
        dsimp only [num, den, Dq, Dr]; rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        field_simp [hP_pos.ne', (show (D (a + r) : ℝ) ≠ 0 by exact_mod_cast (hD_pos r hr).ne')]
      have hsub : Dq / Dr - ((num / den : Int) : ℝ) / (2 : ℝ) ^ 384 = ((num % den : Int) : ℝ) / ((den : ℝ) * (2 : ℝ) ^ 384) := by
        rw [← hnum_eq, hcast]; field_simp [hP_pos.ne', (show (den : ℝ) ≠ 0 by exact_mod_cast hden_p.ne')]; ring
      rw [abs_sub_comm, hsub, abs_div, abs_of_pos (mul_pos (by exact_mod_cast hden_p) hP_pos),
          abs_of_nonneg (by exact_mod_cast Int.emod_nonneg num hden_p.ne')]
      exact (div_le_div_iff₀ (mul_pos (by exact_mod_cast hden_p) hP_pos) hP_pos).mpr
        (by linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast (Int.emod_lt_of_pos num hden_p).le : ((num % den : Int) : ℝ) ≤ (den : ℝ)) hP_pos.le])
    have hDq_Dr_err : |Dq / Dr - gq / gr| ≤ 3 * eps8 * (gq / gr) := by
      have he1 : eps8 ≤ 1 / 3 := heps_le.trans (by norm_num)
      have hDr_lo : (1 - eps8) * gr ≤ Dr := by linarith only [(abs_le.mp hD_r_err).1]
      have hDr_hi : Dr ≤ (1 + eps8) * gr := by linarith only [(abs_le.mp hD_r_err).2]
      have hDq_lo : (1 - eps8) * gq ≤ Dq := by linarith only [(abs_le.mp hD_last_err).1]
      have hDq_hi : Dq ≤ (1 + eps8) * gq := by linarith only [(abs_le.mp hD_last_err).2]
      rw [show Dq / Dr - gq / gr = (Dq * gr - gq * Dr) / (Dr * gr) by field_simp [hDr_p.ne', hgr_p.ne'],
          abs_div, abs_of_pos (mul_pos hDr_p hgr_p),
          show 3 * eps8 * (gq / gr) = (3 * eps8 * gq) / gr by ring, div_le_div_iff₀ (mul_pos hDr_p hgr_p) hgr_p]
      have hnum_bd : |Dq * gr - gq * Dr| ≤ 2 * eps8 * (gq * gr) := by
        rw [abs_le]; constructor <;> nlinarith only [hDr_lo, hDr_hi, hDq_lo, hDq_hi, hgq_p, hgr_p, heps_nn]
      have hden_lo : (2 / 3 : ℝ) * (gr * gr) ≤ Dr * gr := by
        nlinarith only [hDr_lo, mul_le_mul_of_nonneg_right he1 hgr_p.le, hgr_p]
      exact (mul_le_mul_of_nonneg_right hnum_bd hgr_p.le).trans (by
        linarith only [mul_le_mul_of_nonneg_left hden_lo (show 0 ≤ 3 * eps8 * gq by positivity)])
    have hD_tot : |(fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - gq / gr| ≤ (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
      have htri := abs_add_le ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 - Dq / Dr) (Dq / Dr - gq / gr)
      rw [sub_add_sub_cancel] at htri
      have h1_eps : (1 : ℝ) / (2 : ℝ) ^ 384 ≤ ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) := by
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ 13 * (gq / gr) := by
          rw [mul_div_assoc', le_div_iff₀ hgr_p]; linarith only [hgs_rat r (q - 1) (by omega) (by omega)]
        rw [show ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr) = ((2 : ℝ) ^ 13 * (gq / gr)) / (2 : ℝ) ^ 384 by ring]
        exact div_le_div_of_nonneg_right h1_le hP_pos.le
      exact htri.trans ((add_le_add (hDdual_div.trans h1_eps) hDq_Dr_err).trans (by
        linarith only [mul_nonneg heps_nn (div_nonneg hgq_p.le hgr_p.le)]))
    have hD_le2 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 ≤ 2 * (gq / gr) := by
      have h13_384 : (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384 ≤ 1 / 2 := by
        rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 370)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 14)
        have h213 : (2 : ℝ) ^ 13 * 2 = (2 : ℝ) ^ 14 := by norm_num
        exact h213.le.trans (by simpa only [mul_one, one_mul] using h1)
      have he : 4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384 ≤ 1 := by linarith only [heps_le, h13_384, (by norm_num : (4 : ℝ) * (1 / (2 : ℝ) ^ 139) ≤ 1 / 2)]
      nlinarith only [(abs_le.mp hD_tot).2, he, div_nonneg hgq_p.le hgr_p.le]
    have htb : |((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384) -
        w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384)| ≤
        ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 := by
      have hDD_pos : 0 < fpDualD 384 q D a r' := by
        have hD1 := hD_pos (q - 1) (by omega); have hD2 := hD_pos (q - 1 - r') (by omega)
        unfold fpDualD
        have hratio : D (a + (q - 1 - r')) ≤ D (a + (q - 1)) * (2 : Int) ^ 384 := by
          have h1 := hgs_rat r (q - 1) (by omega) (by omega)
          have h2 : Dr ≤ 2 * gr := by nlinarith only [(abs_le.mp hD_r_err).2, heps_le.trans (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 139 ≤ 1), hgr_p]
          have h3 : (1 / 2 : ℝ) * gq ≤ Dq := by nlinarith only [(abs_le.mp hD_last_err).1, heps_le.trans (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 139 ≤ 1 / 2), hgq_p]
          have h14' : Dr ≤ (2 : ℝ) ^ 15 * Dq := by
            calc Dr ≤ 2 * gr := h2
              _ ≤ 2 * ((2 : ℝ) ^ 13 * gq) := mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ ≤ (2 : ℝ) ^ 14 * (2 * Dq) := by linarith only [h3]
              _ = (2 : ℝ) ^ 15 * Dq := by ring
          have hmul := mul_le_mul_of_nonneg_right (h14'.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 15 ≤ 384)) (div_nonneg (by exact_mod_cast hD1.le) hP_pos.le))) hP_pos.le
          dsimp only [Dr, Dq] at hmul; field_simp [hP_pos.ne'] at hmul; rw [mul_comm] at hmul
          exact_mod_cast (by rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; exact hmul : (D (a + (q - 1 - r')) : ℝ) ≤ ((D (a + (q - 1)) * (2 : Int) ^ 384 : Int) : ℝ))
        exact (Int.le_ediv_iff_mul_le hD2).mpr (by linarith only [hratio])
      have hQ := fpTerm_div_bounds (P := 384) (sj := fpSj (fpDualMU 384 q MU a) 0 r' q x) (xr := x r') hDD_pos
      have h1R : w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 <
          (fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 := by
        rw [← hu_eq]; exact_mod_cast hQ.1
      have h2R : (fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 ≤
          w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) := by rw [← hu_eq]; exact_mod_cast hQ.2
      exact abs_le.mpr ⟨by linarith only [h1R], by linarith only [h2R, div_nonneg (add_nonneg hDdual_pos zero_le_one) hP_pos.le]⟩
    -- KEY TIGHT CHECK: `gq ≤ 2^302`, `1/gr ≤ 2^50` → `2^354 * 2^13 = 2^367` → `2^367 / 2^384 = 2^{-17}`!
    have hround_bd : ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1) / (2 : ℝ) ^ 384 ≤ (1 : ℝ) / (2 : ℝ) ^ 17 * (gq * ySq) := by
      have hgq_hi : gq ≤ (2 : ℝ) ^ 302 := by
        dsimp only [gq]; rw [gsSq_rowToCol_eq_gsSqQ B hchol.hdet (by omega)]
        simpa only [Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hgs_hi
      have h1_gr : (1 : ℝ) / gr ≤ (2 : ℝ) ^ 50 :=
        (div_le_iff₀ hgr_p).mpr (by linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 50)).mp (hgs_lb_R r hr)])
      have hgq_gr : gq / gr ≤ (2 : ℝ) ^ 352 := by
        calc gq / gr = gq * (1 / gr) := by ring
          _ ≤ (2 : ℝ) ^ 302 * (2 : ℝ) ^ 50 := mul_le_mul hgq_hi h1_gr (div_nonneg zero_le_one hgr_p.le) (by positivity)
          _ = (2 : ℝ) ^ 352 := by rw [← pow_add]
      have hnum : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ (2 : ℝ) ^ 367 * (gq * ySq) := by
        have h1 : (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1 ≤ (2 : ℝ) ^ 354 := by
          have h2354 : 2 * (2 : ℝ) ^ 352 + 1 ≤ (2 : ℝ) ^ 354 := by
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 352 := one_le_pow₀ (by norm_num)
            calc 2 * (2 : ℝ) ^ 352 + 1 ≤ 2 * (2 : ℝ) ^ 352 + (2 : ℝ) ^ 352 := add_le_add le_rfl hge1
              _ = 3 * (2 : ℝ) ^ 352 := by ring
              _ ≤ 4 * (2 : ℝ) ^ 352 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℝ) ^ 354 := by rw [show (354 : Nat) = 352 + 2 by decide, pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
          calc (fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384 + 1
              ≤ 2 * (gq / gr) + 1 := add_le_add hD_le2 le_rfl
            _ ≤ 2 * (2 : ℝ) ^ 352 + 1 := add_le_add (mul_le_mul_of_nonneg_left hgq_gr (by norm_num)) le_rfl
            _ ≤ (2 : ℝ) ^ 354 := h2354
        have h2 := mul_le_mul_of_nonneg_left hy_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 354); rw [mul_one] at h2
        calc _ ≤ (2 : ℝ) ^ 354 := h1
          _ ≤ (2 : ℝ) ^ 354 * ((2 : ℝ) ^ 13 * (gq * ySq)) := h2
          _ = (2 : ℝ) ^ 367 * (gq * ySq) := by rw [← mul_assoc, ← pow_add]
      calc _ ≤ ((2 : ℝ) ^ 367 * (gq * ySq)) / (2 : ℝ) ^ 384 := div_le_div_of_nonneg_right hnum hP_pos.le
        _ = ((2 : ℝ) ^ 367 / (2 : ℝ) ^ 384) * (gq * ySq) := by ring
        _ = (1 / (2 : ℝ) ^ 17) * (gq * ySq) := by
            congr 1; rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 367 * (2 : ℝ) ^ 17 by rw [← pow_add]]; field_simp
    have hdiff_w : |w_hat r ^ 2 - w r ^ 2| / gr ≤ (1 : ℝ) / (2 : ℝ) ^ 103 * ySq := by
      have hw_r_sq : w r ^ 2 / gr ≤ ySq := by
        rw [hySq_eq]; exact Finset.single_le_sum (fun j hj => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hr)
      set a1 := |w_hat r - w r| / Real.sqrt gr; set b1 := |w r| / Real.sqrt gr
      have hsq_a : a1 ^ 2 ≤ (1 / (2 : ℝ) ^ 210) * ySq := by dsimp only [a1]; rw [div_pow, sq_abs, Real.sq_sqrt hgr_p.le]; exact hw_err_sq r hr
      have hsq_b : b1 ^ 2 ≤ ySq := by dsimp only [b1]; rw [div_pow, sq_abs, Real.sq_sqrt hgr_p.le]; exact hw_r_sq
      have hab : a1 * b1 ≤ (1 / (2 : ℝ) ^ 105) * ySq := by
        have hsq : (a1 * b1) ^ 2 ≤ ((1 / (2 : ℝ) ^ 105) * ySq) ^ 2 := by
          rw [mul_pow, mul_pow, (by norm_num : (1 / (2 : ℝ) ^ 105) ^ 2 = 1 / (2 : ℝ) ^ 210)]
          calc a1 ^ 2 * b1 ^ 2 ≤ ((1 / (2 : ℝ) ^ 210) * ySq) * ySq := mul_le_mul hsq_a hsq_b (sq_nonneg _) (by positivity)
            _ = (1 / (2 : ℝ) ^ 210) * ySq ^ 2 := by ring
        nlinarith only [hsq, mul_nonneg (div_nonneg (abs_nonneg (w_hat r - w r)) (Real.sqrt_nonneg gr)) (div_nonneg (abs_nonneg (w r)) (Real.sqrt_nonneg gr)),
          (show 0 ≤ (1 / (2 : ℝ) ^ 105) * ySq by positivity)]
      have htri_sq : |w_hat r ^ 2 - w r ^ 2| / gr ≤ 2 * (a1 * b1) + a1 ^ 2 := by
        have h0 : |w_hat r ^ 2 - w r ^ 2| ≤ |w_hat r - w r| * (2 * |w r| + |w_hat r - w r|) := by
          rw [show w_hat r ^ 2 - w r ^ 2 = (w_hat r - w r) * (w_hat r + w r) by ring, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 := abs_add_le (w_hat r - w r) (2 * w r)
          rw [show (w_hat r - w r) + 2 * w r = w_hat r + w r by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
          linarith only [h1]
        have heq : |w_hat r - w r| * (2 * |w r| + |w_hat r - w r|) / gr = 2 * (a1 * b1) + a1 ^ 2 := by
          dsimp only [a1, b1]; field_simp [(Real.sqrt_pos.mpr hgr_p).ne']; rw [Real.sq_sqrt hgr_p.le]
        linarith only [div_le_div_of_nonneg_right h0 hgr_p.le, heq]
      nlinarith only [htri_sq, hab, hsq_a, (by norm_num : 2 * (1 / (2 : ℝ) ^ 105) + (1 / (2 : ℝ) ^ 210) ≤ 1 / (2 : ℝ) ^ 103),
        Finset.sum_nonneg (s := Finset.univ) (f := fun c : Fin k => dualVecOfU B a q haq (fun r => (x (q - 1 - r) : ℝ)) c ^ 2) (fun _ _ => sq_nonneg _)]
    have hw_hat_sq : w_hat r ^ 2 / gr ≤ 2 * ySq := by
      have hw_r_sq : w r ^ 2 / gr ≤ ySq := by
        rw [hySq_eq]; exact Finset.single_le_sum (fun j hj => div_nonneg (sq_nonneg _) (hgs_pos j (Finset.mem_range.mp hj)).le) (Finset.mem_range.mpr hr)
      have h1 : (w_hat r ^ 2 - w r ^ 2) / gr ≤ (1 / (2 : ℝ) ^ 103) * ySq := (le_abs_self _).trans (by rw [abs_div, abs_of_pos hgr_p]; exact hdiff_w)
      rw [sub_div] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 103 ≤ 1) (Finset.sum_nonneg fun _ _ => sq_nonneg _ : 0 ≤ ySq), hw_r_sq]
    have h2_abs : |w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - w_hat r ^ 2 * (gq / gr)| ≤
        (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) * (gq * ySq) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc _ ≤ w_hat r ^ 2 * ((4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq / gr)) := mul_le_mul_of_nonneg_left hD_tot (sq_nonneg _)
        _ = (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq * (w_hat r ^ 2 / gr)) := by ring
        _ ≤ (4 * eps8 + (2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) * (gq * (2 * ySq)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_hat_sq hgq_p.le) (by positivity)
        _ = (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) * (gq * ySq) := by ring
    have h3_abs : |w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr)| ≤ (1 : ℝ) / (2 : ℝ) ^ 103 * (gq * ySq) := by
      rw [show w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr) = gq * ((w_hat r ^ 2 - w r ^ 2) / gr) by ring, abs_mul, abs_of_pos hgq_p, abs_div, abs_of_pos hgr_p]
      exact (mul_le_mul_of_nonneg_left hdiff_w hgq_p.le).trans_eq (by ring)
    have htri1 := abs_add_le
      ((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 - w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384))
      (w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - gq * (w r ^ 2 / gr))
    have htri2 := abs_add_le
      (w_hat r ^ 2 * ((fpDualD 384 q D a r' : ℝ) / (2 : ℝ) ^ 384) - w_hat r ^ 2 * (gq / gr))
      (w_hat r ^ 2 * (gq / gr) - gq * (w r ^ 2 / gr))
    rw [sub_add_sub_cancel] at htri1 htri2
    have h14_384 : 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) ≤ 1 / (2 : ℝ) ^ 139 := by
      rw [show 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384) = (2 : ℝ) ^ 14 / (2 : ℝ) ^ 384 by rw [pow_succ]; ring,
          show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 14 * (2 : ℝ) ^ 370 by rw [← pow_add], div_le_div_iff₀ (by positivity) (by positivity)]
      rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 139 ≤ 370)) (by positivity)
    have hcoef : (1 : ℝ) / (2 : ℝ) ^ 17 + (8 * eps8 + 2 * ((2 : ℝ) ^ 13 / (2 : ℝ) ^ 384)) + 1 / (2 : ℝ) ^ 103 ≤ 1 / (2 : ℝ) ^ 16 := by
      linarith only [heps_le, h14_384, (by norm_num : (1 : ℝ) / (2 : ℝ) ^ 17 + 8 * (1 / (2 : ℝ) ^ 139) + 1 / (2 : ℝ) ^ 139 + 1 / (2 : ℝ) ^ 103 ≤ 1 / (2 : ℝ) ^ 16)]
    linarith only [htri1, htri2, htb, hround_bd, h2_abs, h3_abs, mul_le_mul_of_nonneg_right hcoef hQ_pos.le]
  have hrho_eq : (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 -
      gsSq (rowToCol B) (a + (q - 1)) * ySq =
      ∑ r' ∈ Finset.range q, ((fpTerm 384 (fpDualD 384 q D a r') (fpSj (fpDualMU 384 q MU a) 0 r' q x) (x r') : ℝ) / (2 : ℝ) ^ 384 -
        gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r')))) := by
    unfold fpRho fpTailRho; rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div]; simp_rw [Nat.zero_add]
    have hsum_y : gsSq (rowToCol B) (a + (q - 1)) * ySq =
        ∑ r' ∈ Finset.range q, gsSq (rowToCol B) (a + (q - 1)) * (w (q - 1 - r') ^ 2 / gsSq (rowToCol B) (a + (q - 1 - r'))) := by
      rw [hySq_eq, Finset.mul_sum]
      exact Finset.sum_bij (fun r _ => q - 1 - r)
        (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun r1 hr1 r2 hr2 h => by have := Finset.mem_range.mp hr1; have := Finset.mem_range.mp hr2; omega)
        (fun r' hr' => ⟨q - 1 - r', Finset.mem_range.mpr (by have := Finset.mem_range.mp hr'; omega), by have := Finset.mem_range.mp hr'; omega⟩)
        (fun r hr => by rw [show q - 1 - (q - 1 - r) = r by have := Finset.mem_range.mp hr; omega])
    rw [hsum_y, ← Finset.sum_sub_distrib]
  have htot : |(fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q x : ℝ) / (2 : ℝ) ^ 384 -
      gsSq (rowToCol B) (a + (q - 1)) * ySq| ≤ (1 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
    rw [hrho_eq]
    calc _ ≤ ∑ _r' ∈ Finset.range q, (1 / (2 : ℝ) ^ 16) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_err)
      _ = (q : ℝ) * (1 / (2 : ℝ) ^ 16) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (1 / 1001 : ℝ) * (gsSq (rowToCol B) (a + (q - 1)) * ySq) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right (by exact_mod_cast hq28 : (q : ℝ) ≤ 28) (by positivity)).trans (by norm_num))
              hQ_pos.le
  have hab := abs_le.mp htot
  exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩

end Submission.Tower
