import Submission.Tower.FullStep0Wrap
import Submission.Tower.FullStep0Math
import Submission.Tower.FullStep0SR
import Submission.Step0.Step0DBKZMath

/-!
# Tight Step 0 Core Operations (`FullStep0TightOps`)

Clean, modular RV64IM-to-math wrappers built on `FPCholeskyInvTight` (`M_sq = 2^302`, `S1 = 2^156`,
`G_hi ∈ [1, 2^40]`, `G_sqrt = 2^20`, **0 RV64IM instr changes**):
1. `fpCholeskyInvTight_hG_big_50`, `fpCholeskyInvTight_hG_big8_50`, `fpCholeskyInvTight_zero`,
   `fpCholeskyInvTight_mono_G`, `fpCholeskyInvTight_step0G_of_prefix`.
2. `step0_gsSq_ge_one_zero`, `step0_gsSq_lb_50_of_siegel`, `step0_rowSq_le_of_gsSq`,
   `step0_rowMax_le_of_rowSq`, `step0_rowSq_le_of_rowMax`, `step0_sameRowBlock_{refl,trans,of_sub}`,
   `step0_gsSq_le_of_sameRowBlock_lll`.
3. `step0_lllPot_le_51M`, `step0_lllTightParams`, `fpLLLRange_tight_step0` (`cyLLL ≤ 10^18`).
4. `step0_fpCholRefresh_tight` & `step0_fpSizeRedRng_tight` (reusing `fp_cholesky_reduced_err_tight`,
   `srLoopFn_sound_tight`, and `fpChol_all_fit_tight`).
5. `step0_primalSvpRaw_tight` & `step0_dualSvpRaw_tight` (block steps with `η = 1/1001`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0
open HermiteSVP.AnthropicLattice.FPDBKZ

-- =====================================================================
-- Section 1: `FPCholeskyInvTight` Constructors & `G`-Monotonicity
-- =====================================================================

theorem fpCholeskyInvTight_hG_big_50 {k : Nat} (hk65 : k ≤ 65) {G : Nat → ℚ}
    (hGk : G k ≤ (2 : ℚ) ^ 50) :
    G k * (37 / 10 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 384 := by
  have h37 : (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 130 := by
    have h1 : (37 / 10 : ℚ) ^ k ≤ (4 : ℚ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h2 : (4 : ℚ) ^ k ≤ (4 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
    have h3 : (4 : ℚ) ^ 65 = (2 : ℚ) ^ 130 := by
      rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul]
    exact h1.trans (h2.trans_eq h3)
  calc G k * (37 / 10 : ℚ) ^ k * 10000
      ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 130 * (2 : ℚ) ^ 14 := by
        refine mul_le_mul ?_ (by norm_num) (by norm_num) (by positivity)
        exact mul_le_mul hGk h37 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 194 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)

theorem fpCholeskyInvTight_hG_big8_50 {k : Nat} (hk65 : k ≤ 65) {G : Nat → ℚ}
    (hGk : G k ≤ (2 : ℚ) ^ 50) :
    G k * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 384 := by
  have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 195 := by
    have h1 : (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
    have h2 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by
      rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]
    exact h1.trans_eq h2
  calc G k * (8 : ℚ) ^ k * 10000
      ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 195 * (2 : ℚ) ^ 14 := by
        refine mul_le_mul ?_ (by norm_num) (by norm_num) (by positivity)
        exact mul_le_mul hGk h8 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 259 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)

theorem fpCholeskyInvTight_zero {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (hk65 : k ≤ 65) (hdet : (Matrix.of B).det ≠ 0)
    (hG_ge1 : ∀ a, 1 ≤ G a) (hG_le : ∀ a, a ≤ k → G a ≤ G k)
    (hGk : G k ≤ (2 : ℚ) ^ 50) :
    FPCholeskyInvTight B MU D 0 384 0 (136 / 100) G :=
  { hi := Nat.zero_le k, hdet := hdet, halpha_ge := by norm_num, halpha_le := by norm_num
    hG_ge1 := hG_ge1, hG_le := hG_le
    hG_big := fpCholeskyInvTight_hG_big_50 hk65 hGk
    hlow0 := fun h => absurd h (Nat.lt_irrefl 0)
    hD0_exact := fun h => absurd h (Nat.lt_irrefl 0)
    hmu := fun _ _ h => absurd h (Nat.not_lt_zero _)
    hlov := fun _ h => absurd h (Nat.not_lt_zero _)
    hD_err := fun _ h => absurd h (Nat.not_lt_zero _)
    hMU_err := fun _ _ h => absurd h (Nat.not_lt_zero _)
    hMU0_err := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem fpCholeskyInvTight_mono_G {k i : Nat} {G G' : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hinv : FPCholeskyInvTight B MU D i 384 0 (136 / 100) G)
    (heq : ∀ t < i, G' t = G t)
    (hle : ∀ t, G t ≤ G' t)
    (hG_le : ∀ a, a ≤ k → G' a ≤ G' k)
    (hbig : G' k * (37 / 10 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 384) :
    FPCholeskyInvTight B MU D i 384 0 (136 / 100) G' :=
  { hi := hinv.hi, hdet := hinv.hdet, halpha_ge := hinv.halpha_ge, halpha_le := hinv.halpha_le
    hG_ge1 := fun t => (hinv.hG_ge1 t).trans (hle t)
    hG_le := hG_le, hG_big := hbig
    hlow0 := fun hi0 => by rw [heq 0 hi0]; exact hinv.hlow0 hi0
    hD0_exact := hinv.hD0_exact
    hmu := hinv.hmu
    hlov := fun a ha => by rw [heq a (by omega), heq (a + 1) ha]; exact hinv.hlov a ha
    hD_err := fun a ha => by rw [heq a ha]; exact hinv.hD_err a ha
    hMU_err := fun a b ha hb => by rw [heq b (by omega)]; exact hinv.hMU_err a b ha hb
    hMU0_err := hinv.hMU0_err }

theorem fpCholeskyInvTight_step0G_of_prefix {k lo : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G_hi : ℚ}
    (hinv : FPCholeskyInvTight B MU D lo 384 0 (136 / 100) (fun _ => 1))
    (hk65 : k ≤ 65) (hG1 : 1 ≤ G_hi) (hGle : G_hi ≤ (2 : ℚ) ^ 50) :
    FPCholeskyInvTight B MU D lo 384 0 (136 / 100) (step0G lo G_hi) :=
  fpCholeskyInvTight_mono_G hinv
    (fun t ht => by unfold step0G; rw [ite_eq_left ht])
    (fun t => by unfold step0G; split_ifs <;> linarith only [hG1])
    (fun a _ => by unfold step0G; split_ifs <;> first | exact le_rfl | linarith only [hG1] | omega)
    (fpCholeskyInvTight_hG_big_50 hk65 (by unfold step0G; split_ifs; exact one_le_pow₀ (by norm_num); exact hGle))

-- =====================================================================
-- Section 2: Elementary Matrix, Siegel & Quotient Bounds
-- =====================================================================

theorem step0_gsSq_ge_one_zero {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hk1 : 1 ≤ k) :
    (1 : ℚ) ≤ gsSqQ B 0 hk1 := by
  have h0 : bStar B 0 hk1 = fun c => (B ⟨0, hk1⟩ c : ℚ) := by
    funext c; rw [bStar]; simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hgs_eq : gsSqQ B 0 hk1 = ∑ c : Fin k, (B ⟨0, hk1⟩ c : ℚ) ^ 2 := by
    unfold gsSqQ gsDot; rw [h0]; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hnz : ∃ c : Fin k, B ⟨0, hk1⟩ c ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk1⟩ hall)
  obtain ⟨c0, hc0⟩ := hnz
  have h1 : (1 : ℚ) ≤ (B ⟨0, hk1⟩ c0 : ℚ) ^ 2 := by
    have : (1 : Int) ≤ B ⟨0, hk1⟩ c0 ^ 2 := by
      have := Int.one_le_abs hc0; nlinarith only [this, sq_abs (B ⟨0, hk1⟩ c0)]
    exact_mod_cast this
  rw [hgs_eq]
  exact h1.trans (Finset.single_le_sum (fun c _ => sq_nonneg (B ⟨0, hk1⟩ c : ℚ)) (Finset.mem_univ c0))

theorem step0_gsSq_lb_50_of_siegel {k n : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hnk : n ≤ k) (hk65 : k ≤ 65)
    (hsieg : ∀ i (hi : i + 1 < n), gsSqQ B i (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (i + 1) (by omega)) :
    ∀ r (hr : r < n), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B r (by omega) := fun r hr => by
  have h0 := step0_gsSq_ge_one_zero hdet (by omega : 1 ≤ k)
  have hrat := step0_siegel_ratio_le hnk (fun i hi _ => hsieg i hi) (Nat.zero_le 0) (Nat.zero_le r) hr
  simp only [Nat.sub_zero] at hrat
  have hpow : (136 / 100 : ℚ) ^ r ≤ (2 : ℚ) ^ 50 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : r ≤ 65)).trans
      (step0_siegel_pow_65_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 29 ≤ 50)))
  have hgp := (bStar_props B hdet r (by omega)).2.1
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 50)]
  exact h0.trans (hrat.trans ((mul_le_mul_of_nonneg_right hpow hgp.le).trans_eq (mul_comm _ _)))

theorem step0_rowSq_le_of_gsSq {k m e : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hk65 : k ≤ 65) (hmk : m ≤ k)
    (hgs : ∀ l (hl : l < m), gsSqQ B l (by omega) ≤ (2 : ℚ) ^ e)
    (hmu : ∀ r (hr : r < m) l (hl : l < r), |gsMuQ B r l (by omega) (by omega)| ≤ 501 / 1000) :
    ∀ r (hr : r < m), rowSqQ B r (by omega) ≤ (2 : ℚ) ^ (e + 5) := fun r hr => by
  rw [rowSqQ_eq_gsSqQ_add_sum B hdet (by omega)]
  have hsum : ∑ l : Fin r, gsMuQ B r l.val (by omega) (by omega) ^ 2 * gsSqQ B l.val (by omega) ≤
      64 * (501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ e := by
    calc _ ≤ ∑ _l : Fin r, (501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ e :=
          Finset.sum_le_sum fun l _ => by
            have hm2 : gsMuQ B r l.val (by omega) (by omega) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hmu r hr l.val l.isLt) 2
            exact mul_le_mul hm2 (hgs l.val (by omega))
              (bStar_props B hdet l.val (by omega)).2.1.le (by positivity)
      _ = (r : ℚ) * ((501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ e) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ 64 * ((501 / 1000 : ℚ) ^ 2 * (2 : ℚ) ^ e) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ 64)) (by positivity)
      _ = _ := by ring
  calc gsSqQ B r (by omega) + ∑ l : Fin r, gsMuQ B r l.val (by omega) (by omega) ^ 2 * gsSqQ B l.val (by omega)
      ≤ (1 + 64 * (501 / 1000 : ℚ) ^ 2) * (2 : ℚ) ^ e := by linarith only [hgs r hr, hsum]
    _ ≤ (2 : ℚ) ^ 5 * (2 : ℚ) ^ e := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℚ) ^ (e + 5) := by rw [← pow_add, Nat.add_comm]

theorem step0_rowMax_le_of_rowSq {k r e : Nat} {B : Fin k → Fin k → Int} (hr : r < k)
    (hrow : rowSqQ B r hr ≤ (2 : ℚ) ^ (2 * e)) :
    ∀ c : Fin k, (B ⟨r, hr⟩ c).natAbs ≤ 2 ^ e := fun c => by
  have h1 : (B ⟨r, hr⟩ c : ℚ) ^ 2 ≤ rowSqQ B r hr := by
    rw [rowSqQ_eq_sum]; exact Finset.single_le_sum (fun j _ => sq_nonneg (B ⟨r, hr⟩ j : ℚ)) (Finset.mem_univ c)
  have hsq : ((B ⟨r, hr⟩ c).natAbs : ℚ) ^ 2 = (B ⟨r, hr⟩ c : ℚ) ^ 2 := by
    have h := congrArg (fun z : Int => (z : ℚ)) (Int.natAbs_sq (B ⟨r, hr⟩ c))
    simpa only [Int.cast_pow, Int.cast_natCast] using h
  have h2 : ((B ⟨r, hr⟩ c).natAbs : ℚ) ^ 2 ≤ ((2 ^ e : Nat) : ℚ) ^ 2 := by
    rw [hsq]; exact h1.trans (hrow.trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm]))
  exact_mod_cast (show ((B ⟨r, hr⟩ c).natAbs : ℚ) ≤ ((2 ^ e : Nat) : ℚ) by
    nlinarith only [h2, (Nat.cast_nonneg (B ⟨r, hr⟩ c).natAbs : (0 : ℚ) ≤ ((B ⟨r, hr⟩ c).natAbs : ℚ))])

theorem step0_rowSq_le_of_rowMax {k r e : Nat} {B : Fin k → Fin k → Int} (hk65 : k ≤ 65) (hr : r < k)
    (hmax : ∀ c : Fin k, (B ⟨r, hr⟩ c).natAbs ≤ 2 ^ e) :
    rowSqQ B r hr ≤ (2 : ℚ) ^ (2 * e + 7) := by
  rw [rowSqQ_eq_sum]
  calc ∑ c : Fin k, (B ⟨r, hr⟩ c : ℚ) ^ 2
      ≤ ∑ _c : Fin k, ((2 : ℚ) ^ e) ^ 2 :=
        Finset.sum_le_sum fun c _ => by
          have hc : |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ e := by
            have hna : ((B ⟨r, hr⟩ c).natAbs : ℚ) = |(B ⟨r, hr⟩ c : ℚ)| := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
            rw [← hna]; exact_mod_cast hmax c
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    _ = (k : ℚ) * (2 : ℚ) ^ (2 * e) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ (2 * e) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ 128)) (by positivity)
    _ = (2 : ℚ) ^ (2 * e + 7) := by rw [← pow_add, Nat.add_comm]

private theorem delta_row_span {k : Nat} (B : Fin k → Fin k → Int) (i : Fin k) (lim : Nat)
    (hi : i.val < lim) :
    ∃ c : Fin k → Int, (∀ j : Fin k, lim ≤ j.val → c j = 0) ∧
      ∀ r : Fin k, B i r = ∑ j : Fin k, c j * B j r :=
  ⟨fun j => if j = i then 1 else 0,
   fun j hj => by dsimp only; exact ite_eq_right (fun h => by subst h; omega),
   fun r => by
     rw [Finset.sum_eq_single i]
     · simp only [↓reduceIte, one_mul]
     · intro j _ hne; dsimp only; rw [ite_eq_right hne, zero_mul]
     · intro h; exact absurd (Finset.mem_univ i) h⟩

theorem step0_sameRowBlock_refl {k a q : Nat} (B : Fin k → Fin k → Int) :
    SameRowBlock a q B B :=
  { sameLat := HermiteSVP.Gen.sameRowLat_refl B
    fixLeft := fun _ _ => rfl
    fixRight := fun _ _ => rfl
    spanBlock := fun i _ hi2 => delta_row_span B i (a + q) hi2 }

theorem step0_sameRowBlock_trans {k a q : Nat} {B1 B2 B3 : Fin k → Fin k → Int}
    (h12 : SameRowBlock a q B1 B2) (h23 : SameRowBlock a q B2 B3) :
    SameRowBlock a q B1 B3 :=
  { sameLat :=
      ⟨fun i => by
        obtain ⟨c, hc⟩ := h23.sameLat.1 i
        choose d hd using fun j : Fin k => h12.sameLat.1 j
        exact ⟨fun t => ∑ j : Fin k, c j * d j t, fun r => by
          rw [hc r]; simp_rw [hd, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm⟩,
       fun i => by
        obtain ⟨c, hc⟩ := h12.sameLat.2 i
        choose d hd using fun j : Fin k => h23.sameLat.2 j
        exact ⟨fun t => ∑ j : Fin k, c j * d j t, fun r => by
          rw [hc r]; simp_rw [hd, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm⟩⟩
    fixLeft := fun i hi => (h23.fixLeft i hi).trans (h12.fixLeft i hi)
    fixRight := fun i hi => (h23.fixRight i hi).trans (h12.fixRight i hi)
    spanBlock := fun i hi1 hi2 => by
      obtain ⟨c, hc0, hc⟩ := h23.spanBlock i hi1 hi2
      have hd_ex : ∀ j : Fin k, j.val < a + q →
          ∃ d : Fin k → Int, (∀ t : Fin k, a + q ≤ t.val → d t = 0) ∧
            ∀ r : Fin k, B2 j r = ∑ t : Fin k, d t * B1 t r := fun j hj =>
        if hja : a ≤ j.val then h12.spanBlock j hja hj
        else by rw [h12.fixLeft j (by omega)]; exact delta_row_span B1 j (a + q) hj
      let d : Fin k → Fin k → Int := fun j =>
        if hj : j.val < a + q then Classical.choose (hd_ex j hj) else fun _ => 0
      refine ⟨fun t => ∑ j : Fin k, c j * d j t, fun t ht => Finset.sum_eq_zero fun j _ => ?_, fun r => ?_⟩
      · by_cases hj : j.val < a + q
        · have hs := (Classical.choose_spec (hd_ex j hj)).1 t ht
          have : d j t = 0 := by dsimp only [d]; rw [dite_eq_left hj]; exact hs
          rw [this, mul_zero]
        · rw [hc0 j (by omega), zero_mul]
      · rw [hc r]
        calc ∑ j : Fin k, c j * B2 j r
            = ∑ j : Fin k, c j * ∑ t : Fin k, d j t * B1 t r := Finset.sum_congr rfl fun j _ => by
                by_cases hj : j.val < a + q
                · have hs := (Classical.choose_spec (hd_ex j hj)).2 r
                  have hdj : d j = Classical.choose (hd_ex j hj) := by dsimp only [d]; rw [dite_eq_left hj]
                  rw [hdj, ← hs]
                · rw [hc0 j (by omega), zero_mul, zero_mul]
          _ = ∑ t : Fin k, (∑ j : Fin k, c j * d j t) * B1 t r := by
                simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm }

theorem step0_sameRowBlock_of_sub {k a1 q1 a2 q2 : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hlo : a1 ≤ a2) (hhi : a2 + q2 ≤ a1 + q1)
    (hsb : SameRowBlock a2 q2 B1 B2) : SameRowBlock a1 q1 B1 B2 :=
  { sameLat := hsb.sameLat
    fixLeft := fun i hi => hsb.fixLeft i (by omega)
    fixRight := fun i hi => hsb.fixRight i (by omega)
    spanBlock := fun i hi1 hi2 => by
      by_cases h1 : i.val < a2
      · rw [hsb.fixLeft i h1]; exact delta_row_span B1 i (a1 + q1) hi2
      · by_cases h2 : a2 + q2 ≤ i.val
        · rw [hsb.fixRight i h2]; exact delta_row_span B1 i (a1 + q1) hi2
        · obtain ⟨c, hc0, hc⟩ := hsb.spanBlock i (by omega) (by omega)
          exact ⟨c, fun j hj => hc0 j (by omega), hc⟩ }

theorem step0_gsSq_le_of_sameRowBlock_lll {k a q : Nat} {B B_ref : Fin k → Fin k → Int} {eR : Nat}
    (hdet : (Matrix.of B).det ≠ 0) (hdet_ref : (Matrix.of B_ref).det ≠ 0)
    (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hsb : SameRowBlock a q B B_ref)
    (hlov : ∀ r (hr : r + 1 < q), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega))
    (hrow : ∀ t (ht : t < q), rowSqQ B_ref (a + t) (by omega) ≤ (2 : ℚ) ^ eR) :
    ∀ r (hr : r < q), gsSqQ B (a + r) (by omega) ≤ (2 : ℚ) ^ (eR + 29) := fun r hr => by
  have h1 := step0_universal_quotient_bound hdet hdet_ref haq hsb hlov hrow r hr
  have hp : (136 / 100 : ℚ) ^ (q - 1 - r) ≤ (2 : ℚ) ^ 29 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : q - 1 - r ≤ 65)).trans step0_siegel_pow_65_le
  exact h1.trans ((mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by rw [← pow_add, Nat.add_comm]))

-- =====================================================================
-- Section 3: Universal `LLLTightParams` (`M_sq = 2^302`, `S1 = 2^156`, `G_hi ≤ 2^40`)
-- =====================================================================

theorem step0_lllPot_le_51M {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hk65 : k ≤ 65)
    (hgs : ∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 302) :
    lllPot (lllPhi (gramMat B)).toNat ≤ 51000000 := by
  have hbD_le : ∀ m ≤ k, (bD (gramMat B) m : ℚ) ≤ ((2 : ℚ) ^ 302) ^ m := fun m hmk => by
    rw [bD_eq_prod_gsSqQ B hdet hmk]
    calc ∏ j : Fin m, gsSqQ B j.val (by omega)
        ≤ ∏ _j : Fin m, (2 : ℚ) ^ 302 :=
          Finset.prod_le_prod₀ (fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le)
            (fun j _ => hgs j.val (by omega))
      _ = ((2 : ℚ) ^ 302) ^ m := by rw [Finset.prod_const, Finset.card_fin]
  have hphi_Q : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ 628160 := by
    unfold lllPhi; rw [Int.cast_prod]
    calc ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ)
        ≤ ∏ m ∈ Finset.Ico 1 k, (2 : ℚ) ^ (302 * m) :=
          Finset.prod_le_prod₀ (fun m hm => by
            have := (Finset.mem_Ico.mp hm).2
            rw [bD_eq_prod_gsSqQ B hdet (by omega)]
            exact Finset.prod_nonneg fun j _ => (bStar_props B hdet j.val (by omega)).2.1.le)
            (fun m hm => by
              have h := hbD_le m (Finset.mem_Ico.mp hm).2.le
              rwa [← pow_mul] at h)
      _ = (2 : ℚ) ^ (∑ m ∈ Finset.Ico 1 k, 302 * m) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (2 : ℚ) ^ 628160 := pow_le_pow_right₀ (by norm_num) (by
            have hsum : ∑ m ∈ Finset.Ico 1 k, 302 * m ≤ ∑ m ∈ Finset.Ico 1 65, 302 * m :=
              Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hk65)
            have heval : ∑ m ∈ Finset.Ico 1 65, 302 * m = 628160 := by decide
            omega)
  have hphi_nat : (lllPhi (gramMat B)).toNat ≤ 2 ^ 628160 := by
    have hZ : lllPhi (gramMat B) ≤ (2 : Int) ^ 628160 := by exact_mod_cast hphi_Q
    omega
  have hlog : Nat.log2 (lllPhi (gramMat B)).toNat ≤ 628160 := by
    by_cases h0 : (lllPhi (gramMat B)).toNat = 0
    · rw [h0]; decide
    · have hlt : (lllPhi (gramMat B)).toNat < 2 ^ 628161 :=
        lt_of_le_of_lt hphi_nat (Nat.pow_lt_pow_right (by decide) (by decide))
      have h1 := (Nat.log2_lt h0).mpr hlt
      omega
  exact (lllPot_le _).trans (by omega)

theorem step0_lll_cyc_le_1e18 {d : Nat} (hd : d ≤ 65) :
    (2 * 51000000 + d) * LLL_ITER_CYC + 100 ≤ 10 ^ 18 := by
  unfold LLL_ITER_CYC; omega

theorem step0_lllTightParams {k m lo hi : Nat} {B_init : Fin k → Fin k → Int}
    {L_lo_sq G_hi : ℚ}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hG_nn : 0 ≤ G_hi)
    (hG_le : G_hi ≤ (2 : ℚ) ^ 46)
    (hL_min : 0 < lo → (hlohi : lo < hi) →
      ∀ B : Fin k → Fin k → Int, HermiteSVP.Gen.SameRowLat B B_init →
        (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) →
        L_lo_sq ≤ gsSqQ B lo (by omega))
    (hL_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_init (lo - 1) (by omega) ≤ (136 / 100 : ℚ) * L_lo_sq * G_hi) :
    LLLTightParams m lo hi B_init ((2 : ℚ) ^ 302) ((2 : ℚ) ^ 156) ((2 : ℚ) ^ 23) L_lo_sq (step0G lo G_hi) := by
  have hGk : step0G lo G_hi k ≤ (2 : ℚ) ^ 46 := by
    unfold step0G; split_ifs; exact one_le_pow₀ (by norm_num); exact hG_le
  have h92 : (9 / 2 : ℚ) ^ k ≤ (2 : ℚ) ^ 143 := by
    have h1 : (9 / 2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 143 := by
      have h10 : ((9 / 2 : ℚ) ^ 5) ≤ (2 : ℚ) ^ 11 := by norm_num
      have h13 := pow_le_pow_left₀ (by positivity) h10 13
      simpa only [← pow_mul] using h13
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) hk65).trans h1
  have h48 : (48 / 25 : ℚ) ^ k ≤ (2 : ℚ) ^ 65 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 48 / 25) hk65).trans
      (pow_le_pow_left₀ (by positivity) (by norm_num : (48 / 25 : ℚ) ≤ 2) 65)
  exact {
    hk1 := hk1, hk65 := hk65, hlo_hi := hlo_hi, hhi_m := hhi_m, hm_k := hm_k
    hM_nn := by positivity
    hM_le := le_rfl
    hM_S1 := by
      have h65 : (65 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
      calc (65 : ℚ) * (2 : ℚ) ^ 302 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 302 := mul_le_mul_of_nonneg_right h65 (by positivity)
        _ = (2 : ℚ) ^ 309 := by rw [← pow_add]
        _ ≤ (2 : ℚ) ^ 312 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ = ((2 : ℚ) ^ 156) ^ 2 := by rw [← pow_mul]
    hM_156 := by
      have h65 : (65 : ℚ) ≤ (2 : ℚ) ^ 7 := by norm_num
      calc (65 : ℚ) * (2 : ℚ) ^ 302 ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 302 := mul_le_mul_of_nonneg_right h65 (by positivity)
        _ = (2 : ℚ) ^ 309 := by rw [← pow_add]
        _ ≤ (2 : ℚ) ^ 312 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ = ((2 : ℚ) ^ 156) ^ 2 := by rw [← pow_mul]
    hS1_ge := one_le_pow₀ (by norm_num)
    hS1_le := le_rfl
    hGsq_ge := one_le_pow₀ (by norm_num)
    hGsq_sq := by rwa [show ((2 : ℚ) ^ 23) ^ 2 = (2 : ℚ) ^ 46 by rw [← pow_mul]]
    hG_const := fun a ha => by unfold step0G; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    hP_unred := by
      calc 6000 * step0G lo G_hi k * (2 : ℚ) ^ 23 * (9 / 2 : ℚ) ^ k * (2 : ℚ) ^ 156
          ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 46 * (2 : ℚ) ^ 23 * (2 : ℚ) ^ 143 * (2 : ℚ) ^ 156 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ h92 (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (by norm_num) hGk (by unfold step0G; split_ifs; norm_num; exact hG_nn) (by positivity)
        _ = (2 : ℚ) ^ 381 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
    hS1_sr := by
      calc 3 * (48 / 25 : ℚ) ^ k * (2 : ℚ) ^ 23 * (2 : ℚ) ^ 156
          ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * (2 : ℚ) ^ 23 * (2 : ℚ) ^ 156 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (by norm_num) h48 (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 246 := by rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ (2 : ℚ) ^ 254 := pow_le_pow_right₀ (by norm_num) (by decide)
    hlo_gap := fun hlo0 hlohi =>
      ⟨hL_min hlo0 hlohi, by
        simp only [gsSqS_zero]
        unfold step0G
        rw [ite_eq_left (by omega : lo - 1 < lo), ite_eq_right (by omega : ¬lo < lo), mul_one]
        exact hL_gap hlo0 hlohi⟩ }

/-- Universal Step 0 `fpLLLRange` call returning `cy ≤ 10^18` and `LLLMathInvTight`. -/
theorem fpLLLRange_tight_step0 {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hGk_le : G k ≤ (2 : ℚ) ^ 46)
    (hG_const : ∀ a, lo ≤ a → G a = G lo)
    (hL_min : 0 < lo → (hlohi : lo < hi) →
      ∀ B : Fin k → Fin k → Int, HermiteSVP.Gen.SameRowLat B B_init →
        (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) →
        L_lo_sq ≤ gsSqQ B lo (by omega))
    (hL_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_init (lo - 1) (by omega) * G (lo - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G lo)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvTight B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 0 (136 / 100) G)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 302)
    (hrow0 : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_init r hrk 0 ≤ ((2 : ℚ) ^ 156) ^ 2)
    (hB156_0 : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = 0#64) (hx15 : s0.getReg .x15 = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      LLLMathInvTight sb m lo hi B_init ((2 : ℚ) ^ 302) ((2 : ℚ) ^ 156) G hi sf := by
  have P0 := step0_lllTightParams (B_init := B_init) (lo := 0) (hi := 0) (L_lo_sq := 0) (G_hi := (2 : ℚ) ^ 46)
    hk1 hk65 (Nat.zero_le 0) (Nat.zero_le m) hm_k (by positivity) le_rfl
    (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
  have P : LLLTightParams m lo hi B_init ((2 : ℚ) ^ 302) ((2 : ℚ) ^ 156) ((2 : ℚ) ^ 23) L_lo_sq G :=
    { hk1 := hk1, hk65 := hk65, hlo_hi := hlo_hi, hhi_m := hhi_m, hm_k := hm_k
      hM_nn := P0.hM_nn, hM_le := P0.hM_le, hM_S1 := P0.hM_S1, hM_156 := P0.hM_156
      hS1_ge := P0.hS1_ge, hS1_le := P0.hS1_le, hGsq_ge := P0.hGsq_ge
      hGsq_sq := hGk_le.trans_eq (by rw [← pow_mul])
      hG_const := hG_const
      hP_unred := by
        have h92 : (9 / 2 : ℚ) ^ k ≤ (2 : ℚ) ^ 143 := by
          have h10 : ((9 / 2 : ℚ) ^ 5) ≤ (2 : ℚ) ^ 11 := by norm_num
          have h13 := pow_le_pow_left₀ (by positivity) h10 13
          rw [← pow_mul, ← pow_mul] at h13
          exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) hk65).trans h13
        calc 6000 * G k * (2 : ℚ) ^ 23 * (9 / 2 : ℚ) ^ k * (2 : ℚ) ^ 156
            ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 46 * (2 : ℚ) ^ 23 * (2 : ℚ) ^ 143 * (2 : ℚ) ^ 156 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_le_mul ?_ h92 (by positivity) (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (by norm_num) hGk_le (by linarith only [hchol0.hG_ge1 k]) (by positivity)
          _ = (2 : ℚ) ^ 381 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
      hS1_sr := P0.hS1_sr
      hlo_gap := fun hlo0 hlohi => ⟨hL_min hlo0 hlohi, by simpa only [gsSqS_zero] using hL_gap hlo0 hlohi⟩ }
  have hpot := step0_lllPot_le_51M hchol0.hdet hk65 hgs0
  obtain ⟨sf, r, hpc', hm', hcs', hx10', hInv⟩ :=
    fpLLLRange_tight_spec hslice hL hmy mem P hB0_eq hchol0 hgs0 hrow0 hB156_0 hpot hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  have hcy := step0_lll_cyc_le_1e18 (d := hi - lo) (by omega)
  exact ⟨sf, r.mono hcy hcy, hpc', hm', hcs', hx10', hInv⟩

-- =====================================================================
-- Section 4: Tight `fpCholRefresh` & `fpSizeRedRng` Wrappers
-- =====================================================================

private theorem fsto_gram_zero {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hi : i < k) (hj : j < k) :
    (fun a b => if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0) i j =
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ 384 := by
  simp only [hi, hj, ↓reduceDIte]

private theorem fsto_tri_lt {a b i j : Nat} (ha : a < i) (hb : b < a) :
    a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
  have h1 : a * (a + 1) ≤ (i - 1) * i := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm (i - 1) i] at h1
  have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
    rcases a with _ | a'
    · decide
    · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (a' + 1)).two_dvd
      rw [show a' + 1 - 1 = a' by omega] at ht
      have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by
        calc (a' + 1) * (a' + 2) = (a' + 1) * a' + (a' + 1) * 2 := by ring
          _ = 2 * t + (a' + 1) * 2 := by rw [ht]
          _ = 2 * (t + (a' + 1)) := by ring
      rw [show a' + 1 - 1 = a' by omega, show a' + 1 + 1 = a' + 2 by omega,
          ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := Nat.div_le_div_right h1
  omega

/-- Tight `fpCholRefresh(sb, k, 0, m)` (`M_sq = 2^302`, `S1 = 2^156`, `G = fun _ => 1`). -/
theorem step0_fpCholRefresh_tight {regions : MemoryRegions} {image : Image}
    {myBase sb k m ret : Nat} {S : S8SubBases} {s0 : State}
    {B_init : Fin k → Fin k → Int}
    (hslice : SliceAt image myBase (fpCholRefreshCode myBase S))
    (hS : S.SlicesOk image) (hmy : myBase + 32 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hmk : m ≤ k)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hdet : (Matrix.of B_init).det ≠ 0)
    (hgs : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 302)
    (hrow : ∀ r (hr : r < m), rowSqS B_init r (by omega) 0 ≤ ((2 : ℚ) ^ 156) ^ 2)
    (hmu : ∀ a b (ha : a < m) (hb : b < a), |gsMuQ B_init a b (by omega) (by omega)| ≤ 501 / 1000)
    (hlov : ∀ a (ha : a + 1 < m), gsSqS B_init a (by omega) 0 ≤ (136 / 100 : ℚ) * gsSqS B_init (a + 1) (by omega) 0)
    (hlow : ∀ a (ha : a < m), (1 : ℚ) ≤ gsSqS B_init a (by omega) 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = 0#64) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 m) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (CholRefreshMod sb 0 m) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      (∀ r (hr : r < m) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = B_init ⟨r, by omega⟩ ⟨c, hc⟩) ∧
      FPCholeskyInvTight B_init (fun a b => getS sf (muTriAddr sb a b) 7)
        (fun a => getS sf (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1) := by
  have hsb := mem.hsb_lt
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  let Inv : Nat → State → Prop := fun i s =>
    i ≤ m ∧
    (∀ r (hr : r < m) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B_init ⟨r, by omega⟩ ⟨c, hc⟩) ∧
    FPCholeskyInvTight B_init (fun a b => getS s (muTriAddr sb a b) 7)
      (fun a => getS s (dEntryAddr sb a) 14) i 384 0 (136 / 100) (fun _ => 1)
  let C : CholRefreshContract sb k 0 m :=
    { Inv := Inv
      inv_mem := fun i s1 s2 hmem hI => ⟨hI.1, fun r hr c hc =>
        (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (hI.2.1 r hr c hc),
        by
          have hM : (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 :=
            funext fun a => funext fun b => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD : (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 :=
            funext fun a => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          rw [hM, hD]; exact hI.2.2⟩
      step_fit := fun i s _ him hI => by
        obtain ⟨_, hBm, hchol⟩ := hI
        have hik : i < k := by omega
        set MU0 : Nat → Nat → Int := fun a b => getS s (muTriAddr sb a b) 7
        set D0 : Nat → Int := fun a => getS s (dEntryAddr sb a) 14
        set G1 : Nat → Nat → Int := fun a b =>
          if ha : a < k then if hb : b < k then gramMat B_init ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
        have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
          dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
          have hB_s : stateToMat sb m B_init s = B_init := by
            funext r c; dsimp only [stateToMat]; split_ifs with hrm
            · exact hBm r hrm c c.isLt
            · rfl
          rw [stateToMat_gram_eq him (by omega) hmk, hB_s]
        have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
          have herr := hchol.hD_err j hj
          have hgp := gsSqS_pos B_init hdet (by omega : j < k) 0
          have hsm : (1 : ℚ) * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
            rw [div_le_div_iff₀ hP_pos (by norm_num)]
            have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
            linarith only [hmul, hchol.hG_big]
          have hlo : (9999 / 10000 : ℚ) * gsSqS B_init j (by omega) 0 ≤ (D0 j : ℚ) / (2 : ℚ) ^ 384 := by
            linarith only [(abs_le.mp herr).1, mul_le_mul_of_nonneg_right hsm hgp.le]
          exact_mod_cast (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
        have hred1 := fp_cholesky_reduced_err_tight hchol hik (by decide : 0 ≤ 384)
          (fun j hj => hmu i j him hj)
          (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
          (fun j hj => by rw [fpCholRShift_eq]; congr 1; exact fsto_gram_zero B_init hik (by omega))
          (fun _ _ => rfl)
        have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
          have herr := (hred1.1 j hj).2
          have hsm : (27 / 20 : ℚ) * ((1 : ℚ) * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
            rw [one_mul, mul_div_assoc', div_le_div_iff₀ hP_pos (by norm_num)]
            have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
            have hbig := hchol.hG_big; rw [one_mul] at hbig
            calc (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j * 1000
                ≤ (37 / 10 : ℚ) ^ k * 10000 := by
                  have h1 : (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j ≤ (37 / 10 : ℚ) ^ k * 10 := by
                    calc (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j
                        ≤ 10 * (37 / 10 : ℚ) ^ j := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                      _ ≤ 10 * (37 / 10 : ℚ) ^ k := mul_le_mul_of_nonneg_left hmul (by norm_num)
                      _ = (37 / 10 : ℚ) ^ k * 10 := mul_comm _ _
                  exact (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans_eq (by ring)
              _ ≤ 1 * (2 : ℚ) ^ 384 := by rw [one_mul]; exact hbig
          have htri := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_init i j hik (by omega))
            (gsMuQ B_init i j hik (by omega))
          rw [sub_add_cancel] at htri
          linarith only [htri, herr, hsm, hmu i j him hj]
        have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
          have h1 := hM1_one j hj
          rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
          have h2 : |fpCholMUShift G1 MU0 D0 i j| ≤ (2 : Int) ^ 384 := by exact_mod_cast h1
          have h3 : (2 : Int) ^ 384 < (2 : Int) ^ 447 := pow_lt_pow_right₀ (by decide) (by decide)
          have := abs_le.mp h2; omega
        have hsm_one : ∀ j (hj : j < i), (1 : ℚ) * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := fun j hj => by
          rw [one_mul, div_le_one hP_pos]
          have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
          have hbig := hchol.hG_big; rw [one_mul] at hbig
          calc (37 / 10 : ℚ) ^ j ≤ (37 / 10 : ℚ) ^ k := hmul
            _ ≤ (37 / 10 : ℚ) ^ k * 10000 := le_mul_of_one_le_right (by positivity) (by norm_num)
            _ ≤ (2 : ℚ) ^ 384 := hbig
        obtain ⟨hG1_fit, hT1_fit, hP1_fit, _⟩ :=
          fpChol_all_fit_tight hchol hik hk65 le_rfl (by decide : 0 ≤ 384)
            (one_le_pow₀ (by norm_num) : (1 : ℚ) ≤ (2 : ℚ) ^ 156) le_rfl
            (fun r hr => hrow r (by omega))
            (fun l hl => by
              unfold gsSqS; rw [pow_zero, div_one]
              exact (hgs l (by omega)).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)))
            G1
            (fun j hj => by simp only [Nat.sub_zero]; exact fsto_gram_zero B_init hik (by omega))
            (fun j hj => (hred1.1 j hj).1.trans (by
              have hgp := (gsSqS_pos B_init hdet (by omega : j < k) 0).le
              have h1 := mul_le_mul_of_nonneg_right (hsm_one j hj) hgp
              linarith only [h1, hgp]))
            (fun j hj => (hred1.1 j hj).2.trans (by
              have hmul := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k)
              have hbig := hchol.hG_big; rw [one_mul] at hbig
              rw [one_mul, mul_div_assoc', div_le_one hP_pos]
              calc (27 / 20 : ℚ) * (37 / 10 : ℚ) ^ j
                  ≤ 10000 * (37 / 10 : ℚ) ^ j := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                _ ≤ 10000 * (37 / 10 : ℚ) ^ k := mul_le_mul_of_nonneg_left hmul (by norm_num)
                _ = (37 / 10 : ℚ) ^ k * 10000 := mul_comm _ _
                _ ≤ (2 : ℚ) ^ 384 := hbig))
            (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
        refine ⟨G1, MU0, D0, hG1_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
          hG1_fit, hT1_fit, hP1_fit, hM1_447, fun s' hme hMU_new hD_new => ?_⟩
        have hMU_old : ∀ a < i, ∀ b < a, getS s' (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
          have ha_tri : a * (a - 1) / 2 + b < 2080 := by
            have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
          exact getS_congr fun w hw => hme.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_MU OFF_R_ROW OFF_D OFF_DIVTMP
            rintro (h | h | ⟨j, hj, h⟩ | h) <;> try omega
            · have := fsto_tri_lt (j := j) ha hb; omega)
        have hD_old : ∀ a < i, getS s' (dEntryAddr sb a) 14 = D0 a := fun a ha =>
          getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP
            rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)
        have hD0_new : i = 0 → (getS s' (dEntryAddr sb 0) 14 : ℚ) / (2 : ℚ) ^ 384 = gsSqS B_init 0 (by omega) 0 := fun hi0 => by
          subst hi0; rw [hD_new, fpCholRShift_eq]
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
          have hG00 : G1 0 0 = gramMat B_init ⟨0, hik⟩ ⟨0, hik⟩ * (2 : Int) ^ 384 := fsto_gram_zero B_init hik hik
          rw [hG00]
          have hgs0 : gsSqS B_init 0 hik 0 = (gramMat B_init ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
            unfold gsSqS; rw [pow_zero, div_one, ← gsR_self B_init hdet hik, gsR_eq_cholesky B_init hik hik]
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
          rw [hgs0, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ hP_pos.ne']
        have hDi_err : |(getS s' (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_init i hik 0| ≤
            ((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init i hik 0 := by
          by_cases hi0 : i = 0
          · subst hi0; rw [hD0_new rfl, sub_self, abs_zero]
            exact mul_nonneg (by positivity) (gsSqS_pos B_init hdet hik 0).le
          · rw [hD_new]
            have hRi := hred1.2.2 (by omega : 1 ≤ i)
            have hlov_i : gsSqS B_init (i - 1) (by omega) 0 ≤ (136 / 100 : ℚ) * gsSqS B_init i hik 0 := by
              simpa only [show i - 1 + 1 = i by omega] using hlov (i - 1) (by omega)
            calc |(fpCholRShift G1 MU0 D0 i i : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_init i hik 0|
                ≤ (73 / 100 : ℚ) * ((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init (i - 1) (by omega) 0 := hRi
              _ ≤ (73 / 100 : ℚ) * ((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_init i hik 0) :=
                  mul_le_mul_of_nonneg_left hlov_i (by positivity)
              _ = (73 / 100 * 136 / 100 : ℚ) * (((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init i hik 0) := by ring
              _ ≤ 1 * (((1 : ℚ) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_init i hik 0) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (by positivity) (gsSqS_pos B_init hdet hik 0).le)
              _ = _ := one_mul _
        have hchol_next : FPCholeskyInvTight B_init (fun a b => getS s' (muTriAddr sb a b) 7)
            (fun a => getS s' (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) (fun _ => 1) :=
          { hi := by omega, hdet := hdet, halpha_ge := by norm_num, halpha_le := by norm_num
            hG_ge1 := fun _ => le_rfl, hG_le := fun _ _ => le_rfl, hG_big := hchol.hG_big
            hlow0 := fun _ => by rw [one_mul]; exact hlow 0 (by omega)
            hD0_exact := fun _ => by
              by_cases hi0 : i = 0
              · exact hD0_new hi0
              · rw [hD_old 0 (by omega)]; exact hchol.hD0_exact (by omega)
            hmu := fun a b ha hb => by
              by_cases hai : a < i
              · exact hchol.hmu a b hai hb
              · have heq : a = i := by omega
                exact by subst heq; exact hmu a b him hb
            hlov := fun a ha => by
              have := hlov a (by omega); simpa only [mul_one] using this
            hD_err := fun a ha => by
              by_cases hai : a < i
              · rw [hD_old a hai]; exact hchol.hD_err a hai
              · have heq : a = i := by omega
                exact by subst heq; exact hDi_err
            hMU_err := fun a b ha hb => by
              by_cases hai : a < i
              · rw [hMU_old a hai b hb]; exact hchol.hMU_err a b hai hb
              · have heq : a = i := by omega
                exact by subst heq; rw [hMU_new b hb]; exact (hred1.1 b hb).2
            hMU0_err := fun a ha ha0 => by
              by_cases hai : a < i
              · rw [hMU_old a hai 0 ha0]; exact hchol.hMU0_err a hai ha0
              · have heq : a = i := by omega
                exact by subst heq; rw [hMU_new 0 ha0]; exact hred1.2.1 ha0 }
        refine ⟨by omega, fun r hr c hc => ?_, hchol_next⟩
        have hmul : r * k + c < 65 * 65 := by
          have h1 : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold CholMod StoreRowMod muTriAddr dEntryAddr bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)).trans (hBm r hr c hc) }
  have hInv0 : ∀ s1, MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 304)) → C.Inv 0 s1 := fun s1 hme =>
    ⟨Nat.zero_le m, fun r hr c hc => by
      have hmul : r * k + c < 65 * 65 := by
        have h1 : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h0 : getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, by omega⟩ ⟨c, hc⟩ := by
        have := congrFun (congrFun hB0_eq ⟨r, by omega⟩) ⟨c, hc⟩
        dsimp only [stateToMat] at this; rw [ite_eq_left hr] at this; exact this
      exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
        unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)).trans h0,
      fpCholeskyInvTight_zero hk65 hdet (fun _ => le_rfl) (fun _ _ => le_rfl) (one_le_pow₀ (by norm_num))⟩
  obtain ⟨sf, r, hpcf, hmf, hcsf, hInvf⟩ :=
    fpCholRefresh_spec hslice hS hmy mem hk1 hk65 (Nat.zero_le m) (by omega) hret C hInv0 hpc hra hx10 hx11 hx12 hx13
  exact ⟨sf, r.mono (by omega) (by omega), hpcf, hmf, hcsf, hInvf.2.1, hInvf.2.2⟩

end Submission.Tower
