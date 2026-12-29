import Submission.Step0.GenFPLLLLoopMath

/-!
# Unified RV64IM-to-Math Bridge for Fixed-Point `0.99-LLL` (`GenFPLLLBridge`)

Connects `GenFPLLL.fpLLLRange_spec_gen` (`fpLLLRangeCode`) to `GenFPLLLMath.FPCholeskyInvGen`
in ONE unified `LLLLoopContract` instantiation covering BOTH:
1. **Step 0 (`sh2 = 0, trackPsi = 0`, arbitrary `[lo, hi) ⊆ [0, m) ⊆ [0, k)`):**
   - Full `[0, m)` `0.99-LLL` (`fpLLLRange_step0_full_spec`), producing exact `FPCholeskyInv`!
   - Frozen-prefix `[lo, hi)` `0.99-LLL` for `S8` Core-10 / suffix / prefix freezing!
2. **Step 1 (`sh2 = 2 * s_p ≤ 278, trackPsi = 1`, `[0, m) ⊆ [0, k)` on `p · B_0`):**
   - Preserves `PsiInv` (`b_r ∈ p · L' ↔ psi r = 0`), `max_l gsSqQ B l ≤ M_sq`, and `SameRowLat`,
   - Exits cleanly with either `x10 = 0#64` (full `FPCholeskyInvGen` + `gsSqQ B 0 ≥ 2^sh2`)
     or `x10 = 1#64` (early exit `0 < gsSqQ B 0 < 2^sh2`, i.e., `‖(B_0)_0‖ < 2^{s_p}/p ≤ 1/8`)!

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero slow `(2 : Int)^895 := by decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common


-- =====================================================================
-- Section 3: Unified `LLLLoopContract` Instantiation & Headline Specs
-- =====================================================================

/-- Extract the embedded `k × k` integer matrix from RV64IM memory (`OFF_PB0` rows `0..m-1` +
ghost rows `m..k-1` from `B_init`). -/
def stateToMat {k : Nat} (sb m : Nat) (B_init : Fin k → Fin k → Int) (s : State) : Fin k → Fin k → Int :=
  fun r c => if r.val < m then getS s (bEntryAddr sb k r.val c.val) 4 else B_init r c

theorem stateToMat_gram_eq {k : Nat} {sb m r1 r2 : Nat} {B_init : Fin k → Fin k → Int} {s : State}
    (hr1 : r1 < m) (hr2 : r2 < m) (hm : m ≤ k) :
    rowGram4 s (bEntryAddr sb k r1 0) (bEntryAddr sb k r2 0) k =
      gramMat (stateToMat sb m B_init s) ⟨r1, by omega⟩ ⟨r2, by omega⟩ := by
  unfold rowGram4 gramMat stateToMat
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold bEntryAddr
  simp only [hr1, hr2, ↓reduceIte, Nat.add_zero]
  have h1 : sb + OFF_PB0 + 32 * (r1 * k) + 32 * c.val = sb + OFF_PB0 + 32 * (r1 * k + c.val) := by omega
  have h2 : sb + OFF_PB0 + 32 * (r2 * k) + 32 * c.val = sb + OFF_PB0 + 32 * (r2 * k + c.val) := by omega
  rw [h1, h2]

/-- Unified mathematical invariant for `fpLLLRangeCode` at loop index `i ∈ [lo, hi]`. -/
def LLLMathInv {k : Nat} (sb m lo hi sh2 trackPsi p : Nat)
    (B_init : Fin k → Fin k → Int) (psi_init : Nat → Nat)
    (M_sq S1 : ℚ) (G : Nat → ℚ) (i : Nat) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  SameRowLat B B_init ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq) ∧
  (∀ r (hr : r < hi) (hrk : r < k), rowSqS B r hrk sh2 ≤ S1 ^ 2) ∧
  (∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190) ∧
  FPCholeskyInvGen B (fun a b => getS s (muTriAddr sb a b) 7) (fun a => getS s (dEntryAddr sb a) 14)
    i 384 sh2 (136 / 100) G ∧
  (trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s (sb + OFF_P_LIMBS) 4 = p ∧
    PsiInv B B_init (fun r => getU s (psiEntryAddr sb r) 4) psi_init p m)

/-- Early-exit predicate for Step 1 (`trackPsi ≠ 0 ∧ lo = 0`): `0 < gsSqQ B 0 < 2^sh2`,
plus `SameRowLat`, `max_l gsSqQ ≤ M_sq`, and `PsiInv`. -/
def LLLEarlyInv {k : Nat} (sb m sh2 p : Nat) (B_init : Fin k → Fin k → Int) (psi_init : Nat → Nat)
    (M_sq : ℚ) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  SameRowLat B B_init ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq) ∧
  (∃ hk0 : 0 < k, gsSqQ B 0 hk0 < (2 : ℚ) ^ sh2) ∧
  PsiInv B B_init (fun r => getU s (psiEntryAddr sb r) 4) psi_init p m

/-- Helper: `fpLLLRange_math_spec` unified contract parameters (all checked once at entry!). -/
structure LLLMathParams {k : Nat} (m lo hi sh2 trackPsi p : Nat)
    (B_init : Fin k → Fin k → Int) (M_sq S1 G_sqrt L_lo_sq : ℚ) (G : Nat → ℚ) : Prop where
  hk1 : 1 ≤ k
  hk65 : k ≤ 65
  hlo_hi : lo ≤ hi
  hhi_m : hi ≤ m
  hm_k : m ≤ k
  hsh2 : sh2 ≤ 384
  htp : trackPsi ≤ 1
  htp_lo : trackPsi ≠ 0 → lo = 0
  hM_nn : 0 ≤ M_sq
  hM_S1 : (65 : ℚ) * M_sq / (2 : ℚ) ^ sh2 ≤ S1 ^ 2
  hM_190 : (65 : ℚ) * M_sq ≤ ((2 : ℚ) ^ 190) ^ 2
  hS1_ge : 1 ≤ S1
  hS1_le : S1 ≤ (2 : ℚ) ^ 100
  hGsq_ge : 1 ≤ G_sqrt
  hGsq_le : G_sqrt ≤ (2 : ℚ) ^ 60
  hGsq_sq : G k ≤ G_sqrt ^ 2
  hG_const : ∀ a, lo ≤ a → G a = G lo
  hP_unred : 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384
  hS1_sr : 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 ≤ (2 : ℚ) ^ 190
  hlo_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
    (∀ B : Fin k → Fin k → Int, SameRowLat B B_init →
      (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) →
      L_lo_sq ≤ gsSqQ B lo (by omega)) ∧
    gsSqS B_init (lo - 1) (by omega) sh2 * G (lo - 1) ≤
      (136 / 100 : ℚ) * (L_lo_sq / (2 : ℚ) ^ sh2) * G lo
  hsh2_0 : trackPsi = 0 → sh2 = 0

/-- Helper: `fpCholRShift` / `fpCholMUShift` satisfy the `hR_def` / `hMU_def` hypotheses of
`fp_cholesky_reduced_err_gen` and `fp_cholesky_unreduced_err_gen`. -/
private theorem fpCholRShift_matches_def {k : Nat} (B : Fin k → Fin k → Int)
    (Gmat MU : Nat → Nat → Int) (D : Nat → Int) {i mode sh2 : Nat} (hi : i < k) (hmode : mode ≤ 1)
    (hG : ∀ j (hj : j < i + mode), Gmat i j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2)) :
    (∀ j (hj : j < i + mode), fpCholRShift Gmat MU D i j =
      gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2) -
        ∑ l ∈ Finset.range j,
          ((if j < i then MU j l else fpCholMUShift Gmat MU D i l) *
            fpCholRShift Gmat MU D i l) / ((2 : Int) ^ 384)) := fun j hj => by
  rw [fpCholRShift_eq, hG j hj]; rfl

private theorem srState_muRow_mk (r m : Nat → Int) (p l : Nat) :
    (SRState.mk r m p).muRow l = m l := rfl

/-- Helper: build `LLLLoopContract` from `LLLMathParams`. -/
noncomputable def lllMathContract {regions : MemoryRegions} {image : Image}
    {k : Nat} {sb m lo hi sh2 trackPsi p : Nat}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (mem : Step0Mem regions image sb)
    (P : LLLMathParams m lo hi sh2 trackPsi p B_init M_sq S1 G_sqrt L_lo_sq G) :
    LLLLoopContract sb k lo hi sh2 trackPsi where
  Inv := LLLMathInv sb m lo hi sh2 trackPsi p B_init psi_init M_sq S1 G
  pot := fun s => lllPot (lllPhi (gramMat (stateToMat sb m B_init s))).toNat
  Early := LLLEarlyInv sb m sh2 p B_init psi_init M_sq
  step_valid := by
    intro i s hloi hihi hInv
    have hk1 := P.hk1; have hk65 := P.hk65; have hlo_hi := P.hlo_hi
    have hhi_m := P.hhi_m; have hm_k := P.hm_k; have hsb := mem.hsb_lt
    obtain ⟨hlat, hdet_eq, hfix, hgs_le, hrowS, hB190, hchol, hpsi_inv⟩ := hInv
    set B0 := stateToMat sb m B_init s
    set MU0 := fun a b => getS s (muTriAddr sb a b) 7
    set D0 := fun a => getS s (dEntryAddr sb a) 14
    have hik : i < k := by omega
    have him : i < m := by omega
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    have hS1_sq : S1 ^ 2 ≤ (2 : ℚ) ^ 200 := by
      calc S1 ^ 2 ≤ ((2 : ℚ) ^ 100) ^ 2 := pow_le_pow_left₀ (by linarith only [P.hS1_ge]) P.hS1_le 2
        _ = (2 : ℚ) ^ 200 := by rw [← pow_mul]
    set G0 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B0 ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ (384 - sh2) else 0 else 0
    have hG0_eq : ∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - sh2) := by
      intro j hj; dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]
      rw [stateToMat_gram_eq him (by omega) P.hm_k]
    have hG0_gram : ∀ j (hj : j < i), G0 i j = gramMat B0 ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2) := by
      intro j hj; dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]
    have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => (fp_gen_D_pos hchol hj).2
    -- Unreduced Cholesky error bounds on row i
    have hunred := fp_cholesky_unreduced_err_gen hchol hik P.hsh2 P.hS1_ge P.hGsq_ge P.hGsq_sq
      (hrowS i hihi hik) (fpCholRShift G0 MU0 D0 i) (fpCholMUShift G0 MU0 D0 i)
      (fun j hj => by
        have h := fpCholRShift_matches_def B0 G0 MU0 D0 (mode := 0) hik (by decide) (by simpa only [Nat.add_zero] using hG0_gram) j (by omega)
        simpa only [hj, ↓reduceIte] using h)
      (fun _ _ => rfl)
    have hR0_bnd : ∀ j (hj : j < i), |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := by
      intro j hj
      have herr := (hunred j hj).1
      have hcs := gsRS_sq_le_rowSqS_mul_gsSqS B0 hik (by omega : j < k) sh2
      have hgs_j_le : gsSqS B0 j (by omega) sh2 ≤ S1 ^ 2 := by
        unfold gsSqS
        have h1 : gsSqQ B0 j (by omega) ≤ 65 * M_sq := by linarith only [hgs_le j (by omega), P.hM_nn]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1
      have hgsR_le : |gsRS B0 i j hik (by omega) sh2| ≤ S1 ^ 2 := by
        have hsq : (gsRS B0 i j hik (by omega) sh2) ^ 2 ≤ (S1 ^ 2) ^ 2 :=
          hcs.trans (by rw [sq]; exact mul_le_mul (hrowS i hihi hik) hgs_j_le (gsSqS_pos B0 hchol.hdet (by omega) sh2).le (sq_nonneg S1))
        have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (sq_nonneg S1)] at h
      have hsm : G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]
        have hGj : G j ≤ G k := hchol.hG_mono j k (by omega)
        have h10 : (10 : ℚ) ^ j ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hGk_Gsq : 0 ≤ G k * G_sqrt := mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge])
        have hmul : G j * G_sqrt * (10 : ℚ) ^ j * S1 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 := by
          have h1 : G j * G_sqrt ≤ G k * G_sqrt := mul_le_mul_of_nonneg_right hGj (by linarith only [P.hGsq_ge])
          have h2 : G j * G_sqrt * (10 : ℚ) ^ j ≤ G k * G_sqrt * (10 : ℚ) ^ k :=
            mul_le_mul h1 h10 (by positivity) hGk_Gsq
          exact mul_le_mul_of_nonneg_right h2 (by linarith only [P.hS1_ge])
        have hnn : 0 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 :=
          mul_nonneg (mul_nonneg hGk_Gsq (by positivity)) (by linarith only [P.hS1_ge])
        have hP7000 : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ 384 := by
          have heq : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) = 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 := by ring
          rw [heq]; exact P.hP_unred
        exact hmul.trans (le_trans (le_mul_of_one_le_left hnn (by norm_num)) hP7000)
      have htri : |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B0 i j hik (by omega) sh2| +
          |gsRS B0 i j hik (by omega) sh2| := by
        have h := abs_add_le ((fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B0 i j hik (by omega) sh2)
          (gsRS B0 i j hik (by omega) sh2)
        rwa [sub_add_cancel] at h
      have hmul2 : (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384) * gsSqS B0 j (by omega) sh2 ≤ 1 * S1 ^ 2 :=
        mul_le_mul hsm hgs_j_le (gsSqS_pos B0 hchol.hdet (by omega) sh2).le (by norm_num)
      linarith only [htri, herr, hmul2, hgsR_le]
    have hM0_bnd : ∀ j (hj : j < i), |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 240 := by
      intro j hj
      have herr := (hunred j hj).2
      have hmu_le : |gsMuQ B0 i j hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ j := by
        have hgs_j := gsSqS_pos B0 hchol.hdet (by omega : j < k) sh2
        have hr := fp_gen_gsRS_abs_le hchol hik hj (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
          ((hchol.hG_mono j k (by omega)).trans P.hGsq_sq) (hrowS i hihi hik)
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hj sh2, abs_mul, abs_of_pos hgs_j] at hr
        exact le_of_mul_le_mul_right hr hgs_j
      have h65 : (6 / 5 : ℚ) ^ j ≤ (48 / 25 : ℚ) ^ k :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h190 : S1 * G_sqrt * (6 / 5 : ℚ) ^ j ≤ (2 : ℚ) ^ 190 := by
        have hSG_nn : 0 ≤ S1 * G_sqrt := mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
        calc S1 * G_sqrt * (6 / 5 : ℚ) ^ j ≤ S1 * G_sqrt * (48 / 25 : ℚ) ^ k :=
            mul_le_mul_of_nonneg_left h65 hSG_nn
          _ ≤ 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 := by
            have hnn : (0 : ℚ) ≤ (48 / 25 : ℚ) ^ k * G_sqrt * S1 :=
              mul_nonneg (mul_nonneg (by positivity) (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])
            have heq : S1 * G_sqrt * (48 / 25 : ℚ) ^ k = (48 / 25 : ℚ) ^ k * G_sqrt * S1 := by ring
            linarith only [hnn, heq]
          _ ≤ (2 : ℚ) ^ 190 := P.hS1_sr
      have hsm : 4 * (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]
        have hGj : G j ≤ G k := hchol.hG_mono j k (by omega)
        have h10 : (10 : ℚ) ^ j ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hGk_Gsq : 0 ≤ G k * G_sqrt := mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge])
        have hmul : G j * G_sqrt * (10 : ℚ) ^ j * S1 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 := by
          have h1 : G j * G_sqrt ≤ G k * G_sqrt := mul_le_mul_of_nonneg_right hGj (by linarith only [P.hGsq_ge])
          have h2 : G j * G_sqrt * (10 : ℚ) ^ j ≤ G k * G_sqrt * (10 : ℚ) ^ k :=
            mul_le_mul h1 h10 (by positivity) hGk_Gsq
          exact mul_le_mul_of_nonneg_right h2 (by linarith only [P.hS1_ge])
        have hnn : 0 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 :=
          mul_nonneg (mul_nonneg hGk_Gsq (by positivity)) (by linarith only [P.hS1_ge])
        have hP7000 : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ 384 := by
          have heq : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) = 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 := by ring
          rw [heq]; exact P.hP_unred
        rw [one_mul]
        exact (mul_le_mul_of_nonneg_left hmul (by norm_num)).trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) hnn) hP7000)
      have htri : |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega)| +
          |gsMuQ B0 i j hik (by omega)| := by
        have h := abs_add_le ((fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega))
          (gsMuQ B0 i j hik (by omega))
        rwa [sub_add_cancel] at h
      have h240 : (2 : ℚ) ^ 190 + 1 ≤ (2 : ℚ) ^ 240 := by
        have h1 : (2 : ℚ) ^ 190 ≤ (2 : ℚ) ^ 239 := pow_le_pow_right₀ (by norm_num) (by decide)
        have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 239 := one_le_pow₀ (by norm_num)
        have h3 : (2 : ℚ) ^ 240 = (2 : ℚ) ^ 239 + (2 : ℚ) ^ 239 := by rw [pow_succ]; ring
        linarith only [h1, h2, h3]
      linarith only [htri, herr, hsm, hmu_le, h190, h240]
    obtain ⟨hG0_fit, hT0_fit, hP0_fit, hM0_fit⟩ :=
      fpChol_all_fit hchol hik P.hk65 (by decide : 0 ≤ 1) P.hsh2 P.hS1_ge P.hS1_le P.hGsq_ge P.hGsq_le
        (fun r hr => hrowS r (by omega) (by omega)) G0 (by simpa only [Nat.add_zero] using hG0_gram) hR0_bnd hM0_bnd
    refine ⟨G0, MU0, D0, hG0_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
      by simpa only [Nat.add_zero] using hG0_fit,
      by simpa only [Nat.add_zero] using (fun j hj l hl => by
        have h := hT0_fit j hj l hl; simp only [hj, ↓reduceIte] at h; exact h),
      by simpa only [Nat.add_zero] using hP0_fit, hM0_fit, ?_⟩
    -- After unreduced Cholesky (s_c0), size-reduction on row i
    intro s_c0 hme_c0 hmuRow_c0
    have hB_c0 : ∀ r (hr : r ≤ i), ∀ c (hc : c < k), getS s_c0 (bEntryAddr sb k r c) 4 = B0 ⟨r, by omega⟩ ⟨c, hc⟩ := fun r hr c hc => by
      have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r ≤ 64 by omega) hk65; omega
      have h1 : getS s_c0 (bEntryAddr sb k r c) 4 = getS s (bEntryAddr sb k r c) 4 :=
        getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
          unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      rw [h1]; dsimp only [B0, stateToMat]; simp only [show r < m by omega, ↓reduceIte]
    have hp_c0 : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s_c0 (sb + OFF_P_LIMBS) 4 = p ∧
        ∀ r ≤ i, getU s (psiEntryAddr sb r) 4 < 2 ^ 144 ∧ getU s_c0 (psiEntryAddr sb r) 4 = getU s (psiEntryAddr sb r) 4 := by
      intro htp
      obtain ⟨hp0, hplt, hpu, hpsi0⟩ := hpsi_inv htp
      have hpeq : getU s_c0 (sb + OFF_P_LIMBS) 4 = getU s (sb + OFF_P_LIMBS) 4 :=
        getU_congr fun w hw => hme_c0.rdW_eq (by unfold OFF_P_LIMBS; omega) (by
          unfold CholMod OFF_P_LIMBS OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      refine ⟨hp0, hplt, hpeq.trans hpu, fun r hr => ?_⟩
      have hps_lt : getU s (psiEntryAddr sb r) 4 < p := by
        obtain ⟨_, _, _, _, hUp⟩ := hpsi0; exact (hUp r (by omega)).1
      have hps_eq : getU s_c0 (psiEntryAddr sb r) 4 = getU s (psiEntryAddr sb r) 4 :=
        getU_congr fun w hw => hme_c0.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
          unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      exact ⟨by omega, hps_eq⟩
    let Bmat : Nat → Nat → Int := fun r c => if hr : r < k then if hc : c < k then B0 ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0
    let psi0 : Nat → Nat := fun r => getU s (psiEntryAddr sb r) 4
    let sr0 : SRState := { row := fun c => Bmat i c, muRow := fun l => getS s_c0 (muRowAddr sb l) 14, psiI := psi0 i }
    have hsr0_inv : FPSizeRedInvGen B0 B0 MU0 sr0.muRow i i 384 hik S1 (G k) G_sqrt := by
      refine ⟨le_rfl, sameRowLat_refl B0, rfl, fun _ _ => rfl, fun t ht1 ht2 => by omega, ?_, ?_⟩
      · intro l hl
        have hgs_l := gsSqS_pos B0 hchol.hdet (by omega : l < k) sh2
        have hr := fp_gen_gsRS_abs_le hchol hik hl (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
          ((hchol.hG_mono l k (by omega)).trans P.hGsq_sq) (hrowS i hihi hik)
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hl sh2, abs_mul, abs_of_pos hgs_l] at hr
        have hmu_le : |gsMuQ B0 i l hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l := le_of_mul_le_mul_right hr hgs_l
        have hpow : (6 / 5 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hle2 : S1 * G_sqrt * (6 / 5 : ℚ) ^ l ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ i :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge]))
        exact add_le_add (hmu_le.trans hle2) le_rfl
      · intro l hl
        dsimp only [sr0]; rw [hmuRow_c0 l hl]
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        have h1 := (hunred l hl).2
        have hGl : G l ≤ G k := hchol.hG_mono l k (by omega)
        exact h1.trans (mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGl (by linarith only [P.hGsq_ge])) (by positivity))
            (by linarith only [P.hS1_ge]))) (by norm_num))
    have hM_fit_i : (1 + (i : ℚ)) * M_sq ≤ ((2 : ℚ) ^ 190) ^ 2 := by
      have hi65 : (1 + (i : ℚ)) ≤ 65 := by
        have : 1 + i ≤ 65 := by omega
        exact_mod_cast this
      exact (mul_le_mul_of_nonneg_right hi65 P.hM_nn).trans P.hM_190
    have hS1_fit_i : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 190 := by
      have hpow : (48 / 25 : ℚ) ^ i ≤ (48 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      calc 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 := by
            have h1 : 3 * (48 / 25 : ℚ) ^ i ≤ 3 * (48 / 25 : ℚ) ^ k := mul_le_mul_of_nonneg_left hpow (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])
        _ ≤ (2 : ℚ) ^ 190 := P.hS1_sr
    obtain ⟨hsr_fit, B_sr, hlat_sr, hdet_sr, hphi_sr, hoth_sr, hrow_sr, hred_sr, hgs_sr, hrowSq_sr, h190_sr, hfin255_sr, hpsi_sr⟩ :=
      srLoopFn_sound_gen hchol him P.hm_k P.hk65 P.hS1_ge P.hGsq_ge P.hP_unred P.hM_nn hgs_le
        (fun a ha => hB190 a (by omega) (by omega)) hS1_fit_i (hB190 i hihi hik) hM_fit_i
        Bmat (fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, ↓reduceDIte])
        psi0 psi_init (fun htp => (hpsi_inv htp).2.2.2) sr0
        (fun c hc => by dsimp only [sr0, Bmat]; simp only [hik, hc, ↓reduceDIte])
        (fun _ => rfl) hsr0_inv
    refine ⟨Bmat, psi0, p, sr0,
      fun r hr c hc => by rw [hB_c0 r hr c hc]; dsimp only [Bmat]; simp only [Nat.lt_of_le_of_lt hr hik, hc, ↓reduceDIte],
      hp_c0, fun _ _ => rfl, fun l _ => srState_muRow_mk _ _ _ l, fun _ => rfl,
      fun _ => ⟨hsr_fit, hfin255_sr⟩, ?_⟩
    -- After sizeRed (or directly s when i = 0): post-reduction Cholesky (mode = 1)
    intro s_sr hs_i0 hs_i1
    -- Identify `B1 := stateToMat sb m B_init s_sr` with `B_sr` (when i ≥ 1) or `B0` (when i = 0)!
    have hB1_eq : stateToMat sb m B_init s_sr = B_sr := by
      funext r c
      by_cases hi0 : i = 0
      · subst hi0; rw [hs_i0 rfl]
        by_cases hr0 : r.val = 0
        · have := hrow_sr c.val c.isLt
          dsimp only [srLoopFn, sr0, Bmat] at this
          simp only [hik, c.isLt, ↓reduceDIte] at this
          have hrf : r = ⟨0, hik⟩ := Fin.ext hr0
          rw [hrf]; dsimp only [B0] at this; exact this
        · exact (hoth_sr r.val r.isLt hr0 ▸ rfl)
      · obtain ⟨hme_sr, hrow_m, _⟩ := hs_i1 (by omega)
        by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases hri : r.val = i
          · have hrf : r = ⟨i, hik⟩ := Fin.ext hri
            rw [hrf]; dsimp only; rw [hrow_m c.val c.isLt, hrow_sr c.val c.isLt]
          · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
            have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s_c0 (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
                unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
                rintro (h|h|h|h|h|⟨_, h⟩) <;> try omega
                · by_cases hlt : r.val < i
                  · have hmul1 : (r.val + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hmul1
                    have hc := c.isLt
                    omega
                  · have hmul1 : (i + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hmul1
                    omega)
            have h2 : getS s_c0 (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
                unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [h1, h2]
            have h3 : B_sr r c = B0 r c := congrFun (hoth_sr r.val r.isLt hri) c
            rw [h3]; dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          have hri : r.val ≠ i := by omega
          have h3 : B_sr r c = B0 r c := congrFun (hoth_sr r.val r.isLt hri) c
          rw [h3]; dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
    -- Also `MU0` and `D0` on rows `< i` are unchanged in `s_sr`, and `hchol_sr : FPCholeskyInvGen B_sr MU0 D0 i ...`!
    have hchol_sr : FPCholeskyInvGen B_sr MU0 D0 i 384 sh2 (136 / 100) G := by
      have hdet_sr' : (Matrix.of B_sr).det ≠ 0 := by rw [hdet_sr]; exact hchol.hdet
      have hb_sr : ∀ t (ht : t < i), bStar B_sr t (by omega) = bStar B0 t (by omega) := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t iht =>
          intro ht; funext c
          conv_lhs => rw [bStar]
          conv_rhs => rw [bStar]
          dsimp only
          rw [congrFun (hoth_sr t (by omega) (by omega)) c]
          congr 1; refine Finset.sum_congr rfl fun u _ => ?_
          have hu := iht u.val u.isLt (by omega)
          have hrt : (fun r => (B_sr ⟨t, by omega⟩ r : ℚ)) = fun r => (B0 ⟨t, by omega⟩ r : ℚ) := by
            funext r; rw [congrFun (hoth_sr t (by omega) (by omega)) r]
          simp only [hu, hrt]
      have hmu_sr_eq : ∀ a b (ha : a < i) (hb : b < a),
          gsMuQ B_sr a b (by omega) (by omega) = gsMuQ B0 a b (by omega) (by omega) := fun a b ha hb => by
        unfold gsMuQ; rw [hb_sr b (by omega)]
        have hra : (fun r => (B_sr ⟨a, by omega⟩ r : ℚ)) = fun r => (B0 ⟨a, by omega⟩ r : ℚ) := by
          funext r; rw [congrFun (hoth_sr a (by omega) (by omega)) r]
        rw [hra]
      have hsq_sr_eq : ∀ a (ha : a < k), gsSqS B_sr a ha sh2 = gsSqS B0 a ha sh2 := fun a ha => by
        unfold gsSqS; rw [hgs_sr a ha]
      exact ⟨hchol.hi, hdet_sr', hchol.halpha_ge, hchol.halpha_le, hchol.hG_ge1, hchol.hG_mono, hchol.hG_big,
        fun hi0 => by rw [hsq_sr_eq 0 (by omega)]; exact hchol.hlow0 hi0,
        fun a b ha hb => by rw [hmu_sr_eq a b ha hb]; exact hchol.hmu a b ha hb,
        fun a ha => by rw [hsq_sr_eq a (by omega), hsq_sr_eq (a + 1) (by omega)]; exact hchol.hlov a ha,
        fun a ha => by rw [hsq_sr_eq a (by omega)]; exact hchol.hD_err a ha,
        fun a b ha hb => by rw [hmu_sr_eq a b ha hb]; exact hchol.hMU_err a b ha hb⟩
    have hrowS_sr : ∀ r (hr : r ≤ i), rowSqS B_sr r (by omega) sh2 ≤ S1 ^ 2 := by
      intro r hr
      by_cases hri : r = i
      · subst hri; unfold rowSqS
        have h65 : (1 + (r : ℚ)) * M_sq ≤ 65 * M_sq := by
          have hr65 : (r : ℚ) + 1 ≤ 65 := by exact_mod_cast (by omega : r + 1 ≤ 65)
          exact mul_le_mul_of_nonneg_right (by linarith only [hr65]) P.hM_nn
        exact (div_le_div_of_nonneg_right (hrowSq_sr.trans h65) (by positivity)).trans P.hM_S1
      · have hrow_eq : rowSqQ B_sr r (by omega) = rowSqQ B0 r (by omega) := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r (by omega) hri) c]
        unfold rowSqS; rw [hrow_eq]; exact hrowS r (by omega) (by omega)
    set G1 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B_sr ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ (384 - sh2) else 0 else 0
    have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - sh2) := by
      intro j hj; dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
      rw [stateToMat_gram_eq him (by omega) P.hm_k, hB1_eq]
    have hG1_gram : ∀ j (hj : j < i + 1), G1 i j = gramMat B_sr ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2) := by
      intro j hj; dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
    have hred1 := fp_cholesky_reduced_err_gen hchol_sr hik P.hsh2 hred_sr
      (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
      (fun j hj => fpCholRShift_matches_def B_sr G1 MU0 D0 (mode := 1) hik le_rfl hG1_gram j (by omega))
      (fun _ _ => rfl)
    have hR1_bnd : ∀ j (hj : j < i), |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := by
      intro j hj
      have herr := (hred1.1 j hj).1
      have hgs_j_le : gsSqS B_sr j (by omega) sh2 ≤ S1 ^ 2 := by
        unfold gsSqS
        have h1 : gsSqQ B_sr j (by omega) ≤ 65 * M_sq := by
          rw [hgs_sr j (by omega)]; linarith only [hgs_le j (by omega), P.hM_nn]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1
      have hr_le : |gsRS B_sr i j hik (by omega) sh2| ≤ S1 ^ 2 := by
        rw [gsRS_eq_mu_mul_gsSqS B_sr hchol_sr.hdet hik (by omega) hj sh2, abs_mul,
            abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet (by omega) sh2)]
        calc _ ≤ (501 / 1000 : ℚ) * S1 ^ 2 := mul_le_mul (hred_sr j hj) hgs_j_le (gsSqS_pos B_sr hchol_sr.hdet (by omega) sh2).le (by norm_num)
          _ ≤ S1 ^ 2 := by linarith only [sq_nonneg S1]
      have hsm : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol_sr.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol_sr.hG_ge1 k])
        have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith only [hchol_sr.hG_ge1 k]) (by positivity)
        have hGbig : 10000 * (G k * (8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by rw [mul_comm]; exact hchol_sr.hG_big
        exact hmul.trans (le_trans (le_mul_of_one_le_left hnn (by norm_num)) hGbig)
      have htri : |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B_sr i j hik (by omega) sh2| +
          |gsRS B_sr i j hik (by omega) sh2| := by
        have h := abs_add_le ((fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B_sr i j hik (by omega) sh2)
          (gsRS B_sr i j hik (by omega) sh2)
        rwa [sub_add_cancel] at h
      have hmul2 : (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384) * gsSqS B_sr j (by omega) sh2 ≤ 1 * S1 ^ 2 :=
        mul_le_mul hsm hgs_j_le (gsSqS_pos B_sr hchol_sr.hdet (by omega) sh2).le (by norm_num)
      linarith only [htri, herr, hmul2, hr_le]
    have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := by
      intro j hj
      have herr := (hred1.1 j hj).2
      have hsm : 4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol_sr.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol_sr.hG_ge1 k])
        have hnnj : 0 ≤ G j * (8 : ℚ) ^ j := mul_nonneg (by linarith only [hchol_sr.hG_ge1 j]) (by positivity)
        have hGbig : 10000 * (G k * (8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by rw [mul_comm]; exact hchol_sr.hG_big
        have h1 : 4 * (G j * (8 : ℚ) ^ j) ≤ (1 / 1000 : ℚ) * (10000 * (G k * (8 : ℚ) ^ k)) := by
          calc (4 : ℚ) * (G j * (8 : ℚ) ^ j)
              ≤ 10 * (G k * (8 : ℚ) ^ k) := mul_le_mul (by norm_num) hmul hnnj (by norm_num)
            _ = (1 / 1000 : ℚ) * (10000 * (G k * (8 : ℚ) ^ k)) := by ring
        exact h1.trans (mul_le_mul_of_nonneg_left hGbig (by norm_num))
      have htri : |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega)| +
          |gsMuQ B_sr i j hik (by omega)| := by
        have h := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega))
          (gsMuQ B_sr i j hik (by omega))
        rwa [sub_add_cancel] at h
      linarith only [htri, herr, hsm, hred_sr j hj]
    obtain ⟨hG1_fit, hT1_fit, hP1_fit, hM1_fit⟩ :=
      fpChol_all_fit hchol_sr hik P.hk65 le_rfl P.hsh2 P.hS1_ge P.hS1_le P.hGsq_ge P.hGsq_le
        hrowS_sr G1 hG1_gram hR1_bnd (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
    refine ⟨G1, hG1_eq, hG1_fit, hT1_fit, hP1_fit, hM1_fit, ?_⟩
    -- After post-reduction Cholesky (s_c1): Lovász test + Swap/Pass!
    intro s_c1 hme_c1 hR_c1 hM_c1
    -- Helper: `stateToMat s_c1 = B_sr`, `MU[0..i)`, `D[0..i)`, `p`, `psi` unchanged between `s_sr` and `s_c1`
    have hB_c1 : stateToMat sb m B_init s_c1 = B_sr := by
      rw [← hB1_eq]; funext r c
      dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
        exact getS_congr fun w hw => hme_c1.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
          unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      · rfl
    have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := by
      intro j hj
      have h1 := hM1_one j hj
      rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
      have h2 := rat_pow2_to_int_abs h1
      have h384 := int_pow2_lt (a := 384) (b := 447) (by decide)
      exact ⟨(neg_lt_neg h384).le.trans h2.1, lt_of_le_of_lt h2.2 h384⟩
    have hR0_nn : i = 0 → trackPsi ≠ 0 → 0 ≤ fpCholRShift G1 MU0 D0 0 0 := by
      intro hi0 _
      subst hi0
      have h0 := fpCholRShift_matches_def B_sr G1 MU0 D0 (mode := 1) hik le_rfl hG1_gram 0 (by decide)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
      rw [h0]
      have hg_nn : (0 : Int) ≤ gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ := by
        unfold gramMat; simp only [Matrix.of_apply]; exact Finset.sum_nonneg fun c _ => mul_self_nonneg _
      exact mul_nonneg hg_nn (pow_nonneg (by decide) _)
    -- Lovász intermediate bounds when `lo < i`
    have hlov_fit : lo < i →
        let m_v := fpCholMUShift G1 MU0 D0 i (i - 1);
        let d_v := D0 (i - 1);
        let r_v := fpCholRShift G1 MU0 D0 i i;
        (-(2 ^ 895 : Int) ≤ (m_v * m_v) / (2 : Int) ^ 384 ∧ (m_v * m_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) ∧
          100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ 99 * d_v ∧ 99 * d_v < 2 ^ 895) := by
      intro hlo_i m_v d_v r_v
      have hi1 : 1 ≤ i := by omega
      have hm1 := hM1_one (i - 1) (by omega)
      rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at hm1
      have hm_i := rat_pow2_to_int_abs hm1
      have hd_gs : gsSqS B_sr (i - 1) (by omega) sh2 ≤ (2 : ℚ) ^ 200 := by
        unfold gsSqS
        have h1 : gsSqQ B_sr (i - 1) (by omega) ≤ 65 * M_sq := by
          rw [hgs_sr (i - 1) (by omega)]; linarith only [hgs_le (i - 1) (by omega), P.hM_nn]
        exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1).trans hS1_sq
      have hd_q : |(d_v : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * (2 : ℚ) ^ 200 := by
        have herr := hchol_sr.hD_err (i - 1) (by omega)
        have hsm : G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ 384 ≤ 1 := by
          rw [div_le_one hP_pos]
          have hmul : G (i - 1) * (8 : ℚ) ^ (i - 1) ≤ G k * (8 : ℚ) ^ k :=
            mul_le_mul (hchol_sr.hG_mono (i - 1) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol_sr.hG_ge1 k])
          have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith only [hchol_sr.hG_ge1 k]) (by positivity)
          have hGbig : 10000 * (G k * (8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by rw [mul_comm]; exact hchol_sr.hG_big
          exact hmul.trans (le_trans (le_mul_of_one_le_left hnn (by norm_num)) hGbig)
        have htri := abs_add_le ((d_v : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr (i - 1) (by omega) sh2) (gsSqS B_sr (i - 1) (by omega) sh2)
        rw [sub_add_cancel, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet (by omega) sh2)] at htri
        have hmul2 : (G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) sh2 ≤ 1 * (2 : ℚ) ^ 200 :=
          mul_le_mul hsm hd_gs (gsSqS_pos B_sr hchol_sr.hdet (by omega) sh2).le (by norm_num)
        linarith only [htri, herr, hmul2, hd_gs]
      have hd_i : -(2 ^ 585 : Int) ≤ d_v ∧ d_v ≤ 2 ^ 585 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hd_q
        have hpow : 2 * (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 585 := by rw [mul_comm 2, ← pow_succ, ← pow_add]
        exact rat_pow2_to_int_abs (hpow ▸ hd_q)
      have hr_q : |(r_v : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * (2 : ℚ) ^ 200 := by
        have herr := hred1.2 hi1
        have hgs_i : gsSqS B_sr i hik sh2 ≤ (2 : ℚ) ^ 200 := by
          unfold gsSqS
          have h1 : gsSqQ B_sr i hik ≤ 65 * M_sq := by
            rw [hgs_sr i hik]; linarith only [hgs_le i hik, P.hM_nn]
          exact ((div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1).trans hS1_sq
        have hsm : (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) ≤ 1 := by
          have hmul : G (i - 1) * (8 : ℚ) ^ i ≤ G k * (8 : ℚ) ^ k :=
            mul_le_mul (hchol_sr.hG_mono (i - 1) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol_sr.hG_ge1 k])
          have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith only [hchol_sr.hG_ge1 k]) (by positivity)
          have hGbig : 10000 * (G k * (8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by rw [mul_comm]; exact hchol_sr.hG_big
          have h1 : G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384 ≤ 1 :=
            (div_le_one hP_pos).mpr (hmul.trans (le_trans (le_mul_of_one_le_left hnn (by norm_num)) hGbig))
          linarith only [h1]
        have htri := abs_add_le ((r_v : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik sh2) (gsSqS B_sr i hik sh2)
        rw [sub_add_cancel, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet hik sh2)] at htri
        have hmul2 : (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) sh2 ≤ 1 * (2 : ℚ) ^ 200 :=
          mul_le_mul hsm hd_gs (gsSqS_pos B_sr hchol_sr.hdet (by omega) sh2).le (by norm_num)
        linarith only [htri, herr, hmul2, hgs_i]
      have hr_i : -(2 ^ 585 : Int) ≤ r_v ∧ r_v ≤ 2 ^ 585 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hr_q
        have hpow : 2 * (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 585 := by rw [mul_comm 2, ← pow_succ, ← pow_add]
        exact rat_pow2_to_int_abs (hpow ▸ hr_q)
      have ht1_i : -(2 ^ 384 : Int) ≤ (m_v * m_v) / (2 : Int) ^ 384 ∧ (m_v * m_v) / (2 : Int) ^ 384 ≤ 2 ^ 384 := by
        have hpos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
        have hsq_nn : 0 ≤ m_v * m_v := mul_self_nonneg m_v
        have hsq_le : m_v * m_v ≤ (2 : Int) ^ 384 * (2 : Int) ^ 384 := by
          rw [← abs_mul_abs_self]
          exact mul_le_mul (abs_le.mpr hm_i) (abs_le.mpr hm_i) (abs_nonneg _) hpos.le
        exact ⟨le_trans (neg_nonpos.mpr hpos.le) (Int.ediv_nonneg hsq_nn hpos.le),
          Int.ediv_le_of_le_mul hpos hsq_le⟩
      have hmu2d_i : -(2 ^ 585 : Int) ≤ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ≤ 2 ^ 585 := by
        have hpos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
        have hdp : 0 < d_v := hD0_pos (i - 1) (by omega)
        have ht1_nn : 0 ≤ (m_v * m_v) / (2 : Int) ^ 384 := Int.ediv_nonneg (mul_self_nonneg _) hpos.le
        have hprod_le : ((m_v * m_v) / (2 : Int) ^ 384) * d_v ≤ (2 : Int) ^ 585 * (2 : Int) ^ 384 := by
          rw [mul_comm ((2 : Int) ^ 585)]
          exact mul_le_mul ht1_i.2 hd_i.2 hdp.le hpos.le
        exact ⟨le_trans (neg_nonpos.mpr (pow_nonneg (by decide) 585)) (Int.ediv_nonneg (mul_nonneg ht1_nn hdp.le) hpos.le),
          Int.ediv_le_of_le_mul hpos hprod_le⟩
      have h384_lt := int_pow2_lt (a := 384) (b := 895) (by decide)
      have h585_lt := int_mul_pow2_lt (c := 200) (a := 585) (b := 895) (by decide) (by decide)
      have h585_nn : (0 : Int) ≤ (2 : Int) ^ 585 := pow_nonneg (by decide) 585
      have h1_585 : (2 : Int) ^ 585 < 2 ^ 895 := lt_of_le_of_lt (le_mul_of_one_le_left h585_nn (by decide)) h585_lt
      have h2_585 : (2 : Int) * (2 : Int) ^ 585 < 2 ^ 895 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (2 : Int) ≤ 200) h585_nn) h585_lt
      have h99_585 : (99 : Int) * (2 : Int) ^ 585 < 2 ^ 895 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (99 : Int) ≤ 200) h585_nn) h585_lt
      have hsum_lo : -(2 * (2 : Int) ^ 585) ≤ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 := by
        rw [two_mul, neg_add]; exact add_le_add hr_i.1 hmu2d_i.1
      have hsum_hi : r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ≤ 2 * (2 : Int) ^ 585 := by
        rw [two_mul]; exact add_le_add hr_i.2 hmu2d_i.2
      have h100_lo : -(200 * (2 : Int) ^ 585) ≤ 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) := by
        have h := mul_le_mul_of_nonneg_left hsum_lo (by decide : (0 : Int) ≤ 100)
        rwa [mul_neg, ← mul_assoc] at h
      have h100_hi : 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) ≤ 200 * (2 : Int) ^ 585 := by
        have h := mul_le_mul_of_nonneg_left hsum_hi (by decide : (0 : Int) ≤ 100)
        rwa [← mul_assoc] at h
      have h99_lo : -(99 * (2 : Int) ^ 585) ≤ 99 * d_v := by
        have h := mul_le_mul_of_nonneg_left hd_i.1 (by decide : (0 : Int) ≤ 99)
        rwa [mul_neg] at h
      have h99_hi : 99 * d_v ≤ 99 * (2 : Int) ^ 585 := mul_le_mul_of_nonneg_left hd_i.2 (by decide : (0 : Int) ≤ 99)
      exact ⟨⟨(neg_lt_neg h384_lt).le.trans ht1_i.1, lt_of_le_of_lt ht1_i.2 h384_lt⟩,
        ⟨(neg_lt_neg h1_585).le.trans hmu2d_i.1, lt_of_le_of_lt hmu2d_i.2 h1_585⟩,
        ⟨(neg_lt_neg h2_585).le.trans hsum_lo, lt_of_le_of_lt hsum_hi h2_585⟩,
        ⟨(neg_lt_neg h585_lt).le.trans h100_lo, lt_of_le_of_lt h100_hi h585_lt⟩,
        ⟨(neg_lt_neg h99_585).le.trans h99_lo, lt_of_le_of_lt h99_hi h99_585⟩⟩
    refine ⟨hlov_fit, hM1_447, hR0_nn, ?_, ?_⟩
    · -- Swap branch (lo < i ∧ swapCond): transition to i - 1 with strict `pot` drop!
      intro s_sw hlo_i hswap hme_sw hBsw hpsisw
      have hi1 : 1 ≤ i := by omega
      have hlov := fp_lovasz_sound_gen hchol_sr hi1 hik
        (by rw [P.hG_const i (by omega), P.hG_const (i - 1) (by omega)])
        (hred_sr (i - 1) (by omega)) (hred1.2 hi1) (hred1.1 (i - 1) (by omega)).2
        (delta_num := 99) (delta_den := 100) (by decide) (by decide) (by norm_num)
      have hfail := hlov.1 hswap
      clear hlov_fit hM1_447 hG1_fit hT1_fit hP1_fit hM1_fit hR0_nn hswap hlov hG0_fit hT0_fit hP0_fit hM0_fit hsr_fit hR0_bnd hR1_bnd hM1_one hred1
      have h991 : (((99 : Int) : ℚ) / ((100 : Int) : ℚ) + 1 / 1000) = ((991 : Nat) : ℚ) / ((1000 : Nat) : ℚ) := by norm_num
      rw [h991] at hfail
      have hsw_math := fp_swap_decreases_phi_and_preserves_max B_sr hchol_sr.hdet hi1 hik (by decide) (by decide) hfail
      -- Identify `stateToMat s_sw = rowSwap B_sr (i - 1) i`
      have hB_sw_eq : stateToMat sb m B_init s_sw = rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩ := by
        funext r c
        by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases h1 : r.val = i - 1
          · have hr1 : r = ⟨i - 1, by omega⟩ := Fin.ext h1
            rw [hr1, (hBsw c.val c.isLt).1]
            dsimp only [rowSwap]; rw [Equiv.swap_apply_left]
            have := congrFun (congrFun hB_c1 ⟨i, hik⟩) c
            dsimp only [stateToMat] at this; simp only [him, ↓reduceIte] at this; exact this
          · by_cases h2 : r.val = i
            · have hr2 : r = ⟨i, hik⟩ := Fin.ext h2
              rw [hr2, (hBsw c.val c.isLt).2]
              dsimp only [rowSwap]; rw [Equiv.swap_apply_right]
              have := congrFun (congrFun hB_c1 ⟨i - 1, by omega⟩) c
              dsimp only [stateToMat] at this; simp only [show i - 1 < m by omega, ↓reduceIte] at this; exact this
            · have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
              have hne2 : r ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
              dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
              have heq_c1 : getS s_sw (bEntryAddr sb k r.val c.val) 4 = getS s_c1 (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun w hw => hme_sw _ (by unfold bEntryAddr OFF_PB0; omega) (by
                  unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
                  rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> try omega
                  · by_cases hlt : r.val < i - 1
                    · have hmul1 : (r.val + 1) * k ≤ (i - 1) * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1
                      have hc := c.isLt
                      omega
                    · have hmul1 : (i - 1 + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1
                      omega
                  · by_cases hlt : r.val < i
                    · have hmul1 : (r.val + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1
                      have hc := c.isLt
                      omega
                    · have hmul1 : (i + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1
                      omega)
              rw [heq_c1]
              have := congrFun (congrFun hB_c1 r) c
              dsimp only [stateToMat] at this; simp only [hrm, ↓reduceIte] at this; exact this
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : r ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          have h3 : B_sr r c = B0 r c := congrFun (hoth_sr r.val r.isLt (by omega)) c
          rw [h3]; dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
      -- Assemble `LLLMathInv` at `i - 1` and strict `pot` drop
      have hne_sw : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      set B_sw := rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩
      have hdet_sw_abs : |(Matrix.of B_sw).det| = |(Matrix.of B_init).det| := by
        rw [det_rowSwap B_sr hne_sw, abs_neg, hdet_sr, hdet_eq]
      have hdet_sw_nz : (Matrix.of B_sw).det ≠ 0 := by
        rw [det_rowSwap B_sr hne_sw]; exact neg_ne_zero.mpr hchol_sr.hdet
      have hsw_sym : SameRowLat B_sw B_sr :=
        ⟨(sameRowLat_rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩).2,
         (sameRowLat_rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩).1⟩
      have hlat_sw : SameRowLat B_sw B_init := sameRowLat_trans hsw_sym (sameRowLat_trans hlat_sr hlat)
      have hfix_sw : ∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B_sw ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hdisj => by
        have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        funext c; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [congrFun (hoth_sr r hr (by omega)) c]; exact congrFun (hfix r hr hdisj) c
      have hgs_sw : ∀ l (hl : l < k), gsSqQ B_sw l hl ≤ M_sq := fun l hl => by
        have h1 := hsw_math.2 l hl
        have h2 := hgs_le (i - 1) (by omega)
        have h3 := hgs_le l hl
        rw [← hgs_sr (i - 1) (by omega)] at h2
        rw [← hgs_sr l hl] at h3
        exact h1.trans (max_le h2 h3)
      have hrowS_sw : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_sw r hrk sh2 ≤ S1 ^ 2 := fun r hr hrk => by
        by_cases h1 : r = i - 1
        · subst h1
          have hreq : rowSqQ B_sw (i - 1) hrk = rowSqQ B_sr i hik := by
            rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
            refine Finset.sum_congr rfl fun c _ => by dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_left]
          unfold rowSqS; rw [hreq]; exact hrowS_sr i le_rfl
        · by_cases h2 : r = i
          · subst h2
            have hreq : rowSqQ B_sw r hrk = rowSqQ B_sr (r - 1) (by omega) := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              refine Finset.sum_congr rfl fun c _ => by
                dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_right]
            unfold rowSqS; rw [hreq]; exact hrowS_sr (r - 1) (by omega)
          · have hreq : rowSqQ B_sw r hrk = rowSqQ B0 r hrk := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              refine Finset.sum_congr rfl fun c _ => by
                have hne1 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
                have hne2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
                dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                rw [congrFun (hoth_sr r hrk h2) c]
            unfold rowSqS; rw [hreq]; exact hrowS r hr hrk
      have hB190_sw : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_sw ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190 := fun r hr hrk c => by
        by_cases h1 : r = i - 1
        · subst h1; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_left]; exact h190_sr c
        · by_cases h2 : r = i
          · subst h2; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_right]
            rw [congrFun (hoth_sr (r - 1) (by omega) (by omega)) c]; exact hB190 (r - 1) (by omega) (by omega) c
          · have hne1 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
            dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            rw [congrFun (hoth_sr r hrk h2) c]; exact hB190 r hr hrk c
      -- `FPCholeskyInvGen` at `i - 1`: rows `0..i-2` of `B_sw`, `MU`, `D` are unchanged!
      have hMU_sw_eq : ∀ a < i - 1, ∀ b < a, getS s_sw (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        have htri_lt : a * (a - 1) / 2 + b < 2080 := by
          have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hi_k : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have h1 : getS s_sw (muTriAddr sb a b) 7 = getS s_c1 (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_sw _ (by unfold muTriAddr OFF_MU; omega) (by
            unfold LovTestMod SwapRowsMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
            rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
        have h2 : getS s_c1 (muTriAddr sb a b) 7 = getS s_sr (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        have h3 : getS s_sr (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 := by
          have ⟨hme_sr, _, _⟩ := hs_i1 hi1
          have ha' : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          have hb' : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
          exact ha'.trans hb'
        exact h1.trans (h2.trans h3)
      have hD_sw_eq : ∀ a < i - 1, getS s_sw (dEntryAddr sb a) 14 = D0 a := fun a ha => by
        have hi_k : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have h1 : getS s_sw (dEntryAddr sb a) 14 = getS s_c1 (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_sw _ (by unfold dEntryAddr OFF_D; omega) (by
            unfold LovTestMod SwapRowsMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
            rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
        have h2 : getS s_c1 (dEntryAddr sb a) 14 = getS s_sr (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        have h3 : getS s_sr (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 := by
          have ⟨hme_sr, _, _⟩ := hs_i1 hi1
          have ha' : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          have hb' : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          exact ha'.trans hb'
        exact h1.trans (h2.trans h3)
      have hb_sw_lt : ∀ t (ht : t < i - 1), bStar B_sw t (by omega) = bStar B_sr t (by omega) := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t iht =>
          intro ht; funext c
          conv_lhs => rw [bStar]
          conv_rhs => rw [bStar]
          dsimp only
          have hne1 : (⟨t, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨t, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hrt : (fun r => (B_sw ⟨t, by omega⟩ r : ℚ)) = fun r => (B_sr ⟨t, by omega⟩ r : ℚ) := by
            funext r; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [show (B_sw ⟨t, by omega⟩ c : ℚ) = (B_sr ⟨t, by omega⟩ c : ℚ) from congrFun hrt c, hrt]
          congr 1; refine Finset.sum_congr rfl fun u _ => by rw [iht u.val u.isLt (by omega)]
      have hsq_sw_lt : ∀ a (ha : a < i - 1), gsSqS B_sw a (by omega) sh2 = gsSqS B_sr a (by omega) sh2 := fun a ha => by
        unfold gsSqS gsSqQ; rw [hb_sw_lt a ha]
      have hmu_sw_lt : ∀ a b (ha : a < i - 1) (hb : b < a),
          gsMuQ B_sw a b (by omega) (by omega) = gsMuQ B_sr a b (by omega) (by omega) := fun a b ha hb => by
        unfold gsMuQ; rw [hb_sw_lt b (by omega)]
        have hne1 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hra : (fun r => (B_sw ⟨a, by omega⟩ r : ℚ)) = fun r => (B_sr ⟨a, by omega⟩ r : ℚ) := by
          funext r; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [hra]
      have hchol_sw : FPCholeskyInvGen B_sw (fun a b => getS s_sw (muTriAddr sb a b) 7)
          (fun a => getS s_sw (dEntryAddr sb a) 14) (i - 1) 384 sh2 (136 / 100) G :=
        ⟨by omega, hdet_sw_nz, hchol_sr.halpha_ge, hchol_sr.halpha_le, hchol_sr.hG_ge1, hchol_sr.hG_mono, hchol_sr.hG_big,
          fun h0 => by rw [hsq_sw_lt 0 h0]; exact hchol_sr.hlow0 (by omega),
          fun a b ha hb => by rw [hmu_sw_lt a b ha hb]; exact hchol_sr.hmu a b (by omega) hb,
          fun a ha => by rw [hsq_sw_lt a (by omega), hsq_sw_lt (a + 1) ha]; exact hchol_sr.hlov a (by omega),
          fun a ha => by rw [hD_sw_eq a ha, hsq_sw_lt a ha]; exact hchol_sr.hD_err a (by omega),
          fun a b ha hb => by rw [hMU_sw_eq a ha b hb, hmu_sw_lt a b ha hb]; exact hchol_sr.hMU_err a b (by omega) hb⟩
      have hpsi_sw : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s_sw (sb + OFF_P_LIMBS) 4 = p ∧
          PsiInv B_sw B_init (fun r => getU s_sw (psiEntryAddr sb r) 4) psi_init p m := by
        intro htp
        obtain ⟨hp0, hplt, hpu, _⟩ := hpsi_inv htp
        have hi_k : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hpu_sw : getU s_sw (sb + OFF_P_LIMBS) 4 = p := by
          have h1 : getU s_sw (sb + OFF_P_LIMBS) 4 = getU s_c1 (sb + OFF_P_LIMBS) 4 :=
            getU_congr fun w hw => hme_sw _ (by unfold OFF_P_LIMBS; omega) (by
              unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr OFF_P_LIMBS OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
              rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
          have h2 : getU s_c1 (sb + OFF_P_LIMBS) 4 = getU s_sr (sb + OFF_P_LIMBS) 4 :=
            getU_congr fun w hw => hme_c1.rdW_eq (by unfold OFF_P_LIMBS; omega) (by
              unfold CholMod OFF_P_LIMBS OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          have ⟨hme_sr, _, _⟩ := hs_i1 hi1
          have h3 : getU s_sr (sb + OFF_P_LIMBS) 4 = getU s_c0 (sb + OFF_P_LIMBS) 4 :=
            getU_congr fun w hw => hme_sr.rdW_eq (by unfold OFF_P_LIMBS; omega) (by
              unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_P_LIMBS OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          exact h1.trans (h2.trans (h3.trans (hp_c0 htp).2.2.1))
        -- Connect `getU s_c1 (psiEntryAddr sb r) 4` to `if r = i then srLoopFn.psiI else psi0 r`
        have hpsi_c1 : ∀ r < m, getU s_c1 (psiEntryAddr sb r) 4 =
            if r = i then (srLoopFn Bmat MU0 psi0 p trackPsi i sr0).psiI else psi0 r := by
          intro r hr
          have h1 : getU s_c1 (psiEntryAddr sb r) 4 = getU s_sr (psiEntryAddr sb r) 4 :=
            getU_congr fun w hw => hme_c1.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
              unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          rw [h1]
          have ⟨hme_sr, _, hpsi_i_sr⟩ := hs_i1 hi1
          by_cases hri : r = i
          · subst hri; simp only [↓reduceIte]; exact hpsi_i_sr htp
          · simp only [hri, ↓reduceIte]
            have h2 : getU s_sr (psiEntryAddr sb r) 4 = getU s_c0 (psiEntryAddr sb r) 4 :=
              getU_congr fun w hw => hme_sr.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PSI_ARR OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
                rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
            have h3 : getU s_c0 (psiEntryAddr sb r) 4 = getU s (psiEntryAddr sb r) 4 :=
              getU_congr fun w hw => hme_c0.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            exact h2.trans h3
        refine ⟨hp0, hplt, hpu_sw, PsiInv.rowSwap (hpsi_sr htp) hi1 him
          (by rw [(hpsisw htp).1, hpsi_c1 i him])
          (by rw [(hpsisw htp).2, hpsi_c1 (i - 1) (by omega)])
          (fun r hr hne1 hne2 => by
            have h1 : getU s_sw (psiEntryAddr sb r) 4 = getU s_c1 (psiEntryAddr sb r) 4 :=
              getU_congr fun w hw => hme_sw _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PSI_ARR OFF_PB0 OFF_FP_TB OFF_DIVTMP
                rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
            rw [h1, hpsi_c1 r hr])⟩
      -- Strict potential drop!
      have hpot_lt : lllPot (lllPhi (gramMat (stateToMat sb m B_init s_sw))).toNat <
          lllPot (lllPhi (gramMat (stateToMat sb m B_init s))).toNat := by
        rw [hB_sw_eq]
        change lllPot (lllPhi (gramMat B_sw)).toNat < lllPot (lllPhi (gramMat B0)).toNat
        have hpos_sw : 0 < lllPhi (gramMat B_sw) := lllPhi_pos B_sw hdet_sw_nz
        have hpos_0 : 0 < lllPhi (gramMat B0) := lllPhi_pos B0 hchol.hdet
        have hdrop_int : (1000 : Int) * lllPhi (gramMat B_sw) < 991 * lllPhi (gramMat B0) := by
          rw [← hphi_sr]; exact hsw_math.1
        exact lllPot_lt_of_drop (by omega) (by omega)
      exact ⟨by dsimp only [LLLMathInv]; rw [hB_sw_eq]; exact ⟨hlat_sw, hdet_sw_abs, hfix_sw, hgs_sw, hrowS_sw, hB190_sw, hchol_sw, hpsi_sw⟩,
        hpot_lt⟩
    · -- Pass branch (`i = lo ∨ ¬swapCond`): transition to `Early` (when i=0, trackPsi≠0, D[0]<2^384) OR `Inv (i + 1)`!
      intro s_st hpass hme_st hMU_st hD_st
      clear hlov_fit hG1_fit hT1_fit hP1_fit hM1_fit hG0_fit hT0_fit hP0_fit hM0_fit hsr_fit hR0_bnd hR1_bnd hM1_one
      have hi_k : i * k + k ≤ 65 * 65 := by
        have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at h; exact h
      have hi_tri : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
      have hB_st_eq : stateToMat sb m B_init s_st = B_sr := by
        rw [← hB_c1]; funext r c
        dsimp only [stateToMat]; split_ifs with hrm
        · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
          exact getS_congr fun w hw => hme_st _ (by unfold bEntryAddr OFF_PB0; omega) (by
            unfold LovTestMod StoreRowMod bEntryAddr fpSlotAddr muTriAddr dEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D
            rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
        · rfl
      have hdet_sr_abs : |(Matrix.of B_sr).det| = |(Matrix.of B_init).det| := by rw [hdet_sr, hdet_eq]
      have hgs_sr_le : ∀ l (hl : l < k), gsSqQ B_sr l hl ≤ M_sq := fun l hl => by rw [hgs_sr l hl]; exact hgs_le l hl
      have hpsi_st : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s_st (sb + OFF_P_LIMBS) 4 = p ∧
          PsiInv B_sr B_init (fun r => getU s_st (psiEntryAddr sb r) 4) psi_init p m := by
        intro htp
        obtain ⟨hp0, hplt, hpu, _⟩ := hpsi_inv htp
        have hpu_st : getU s_st (sb + OFF_P_LIMBS) 4 = p := by
          have h1 : getU s_st (sb + OFF_P_LIMBS) 4 = getU s_c1 (sb + OFF_P_LIMBS) 4 :=
            getU_congr fun w hw => hme_st _ (by unfold OFF_P_LIMBS; omega) (by
              unfold LovTestMod StoreRowMod fpSlotAddr muTriAddr dEntryAddr OFF_P_LIMBS OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D
              rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
          have h2 : getU s_c1 (sb + OFF_P_LIMBS) 4 = getU s_sr (sb + OFF_P_LIMBS) 4 :=
            getU_congr fun w hw => hme_c1.rdW_eq (by unfold OFF_P_LIMBS; omega) (by
              unfold CholMod OFF_P_LIMBS OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          by_cases hi0 : i = 0
          · rw [h1, h2, hs_i0 hi0, hpu]
          · have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
            have h3 : getU s_sr (sb + OFF_P_LIMBS) 4 = getU s_c0 (sb + OFF_P_LIMBS) 4 :=
              getU_congr fun w hw => hme_sr.rdW_eq (by unfold OFF_P_LIMBS; omega) (by
                unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_P_LIMBS OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
                rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
            exact h1.trans (h2.trans (h3.trans (hp_c0 htp).2.2.1))
        obtain ⟨hp0', hmk', U, hUB, hUpsi⟩ := hpsi_sr htp
        refine ⟨hp0, hplt, hpu_st, hp0', hmk', U, hUB, fun r hr => ?_⟩
        have hpsi_r : getU s_st (psiEntryAddr sb r) 4 =
            if r = i then (srLoopFn Bmat MU0 psi0 p trackPsi i sr0).psiI else psi0 r := by
          have h1 : getU s_st (psiEntryAddr sb r) 4 = getU s_c1 (psiEntryAddr sb r) 4 :=
            getU_congr fun w hw => hme_st _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
              unfold LovTestMod StoreRowMod fpSlotAddr psiEntryAddr muTriAddr dEntryAddr OFF_PSI_ARR OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D
              rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
          have h2 : getU s_c1 (psiEntryAddr sb r) 4 = getU s_sr (psiEntryAddr sb r) 4 :=
            getU_congr fun w hw => hme_c1.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
              unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          rw [h1, h2]
          by_cases hi0 : i = 0
          · subst hi0; rw [hs_i0 rfl]; dsimp only [srLoopFn, sr0, psi0]
            by_cases hr0 : r = 0
            · subst hr0; simp only [↓reduceIte]
            · simp only [hr0, ↓reduceIte]
          · have ⟨hme_sr, _, hpsi_i_sr⟩ := hs_i1 (by omega)
            by_cases hri : r = i
            · subst hri; simp only [↓reduceIte]; exact hpsi_i_sr htp
            · simp only [hri, ↓reduceIte]
              have h3 : getU s_sr (psiEntryAddr sb r) 4 = getU s_c0 (psiEntryAddr sb r) 4 :=
                getU_congr fun w hw => hme_sr.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                  unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PSI_ARR OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
                  rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
              have h4 : getU s_c0 (psiEntryAddr sb r) 4 = getU s (psiEntryAddr sb r) 4 :=
                getU_congr fun w hw => hme_c0.rdW_eq (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
                  unfold CholMod psiEntryAddr OFF_PSI_ARR OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
              exact h3.trans h4
        dsimp only; rw [hpsi_r]; exact hUpsi r hr
      -- Exact `D[0]` formula when `i = 0`
      have hD0_exact : i = 0 → getS s_st (dEntryAddr sb 0) 14 =
          gramMat B_sr ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ (384 - sh2) := by
        intro hi0; subst hi0
        rw [hD_st]
        have h0 := fpCholRShift_matches_def B_sr G1 MU0 D0 (mode := 1) hik le_rfl hG1_gram 0 (by decide)
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using h0
      constructor
      · -- Early exit: `i = 0 ∧ trackPsi ≠ 0 ∧ D[0] < 2^384`
        rintro ⟨hi0, htp, hlt384⟩
        dsimp only [LLLEarlyInv]; rw [hB_st_eq]
        refine ⟨sameRowLat_trans hlat_sr hlat, hdet_sr_abs, hgs_sr_le, ⟨by omega, ?_⟩, (hpsi_st htp).2.2.2⟩
        have h0 := hD0_exact hi0
        rw [h0] at hlt384
        have hgs0 : gsSqQ B_sr 0 (by omega) = (gramMat B_sr ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
          have := gsR_self B_sr hchol_sr.hdet (by omega : 0 < k)
          have hch := gsR_eq_cholesky B_sr (by omega : 0 < k) (by omega : 0 < k)
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [← this, hch]
        rw [hgs0]
        have hltQ : ((gramMat B_sr ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ (384 - sh2) : Int) : ℚ) < (2 : ℚ) ^ 384 := by
          exact_mod_cast hlt384
        have hdiv := (div_lt_one hP_pos).mpr hltQ
        rw [gram_shift_div_pow P.hsh2] at hdiv
        exact (div_lt_one (by positivity : (0 : ℚ) < (2 : ℚ) ^ sh2)).mp hdiv
      · -- Normal pass: advance `LLLMathInv` from `i` to `i + 1` with `pot s_st ≤ pot s`!
        intro hnot_early
        have hMU_st_old : ∀ a < i, ∀ b < a, getS s_st (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
          have ha_tri : a * (a - 1) / 2 + b < 2080 := by
            have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
          have h1 : getS s_st (muTriAddr sb a b) 7 = getS s_c1 (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_st _ (by unfold muTriAddr OFF_MU; omega) (by
              unfold LovTestMod StoreRowMod fpSlotAddr muTriAddr dEntryAddr OFF_MU OFF_FP_TB OFF_DIVTMP OFF_D
              rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> try omega
              have hlt_idx : a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
                have hle_a : a ≤ i - 1 := by omega
                have h1 : a * (a - 1) / 2 + b < a * (a - 1) / 2 + a := by omega
                have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
                  rcases a with _ | a'
                  · decide
                  · have : (a' + 1) * a' / 2 + (a' + 1) = (a' + 1) * (a' + 2) / 2 := by
                      have hev : 2 ∣ (a' + 1) * a' := Nat.even_mul_pred_self (a' + 1) |>.two_dvd
                      obtain ⟨t, ht⟩ := hev
                      have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by
                        rw [Nat.mul_add, ht]; ring
                      rw [ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
                    simpa only [Nat.add_sub_cancel] using this
                have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := by
                  have : a * (a + 1) ≤ (i - 1) * i := Nat.mul_le_mul hle_a (by omega)
                  rw [Nat.mul_comm (i - 1) i] at this
                  exact Nat.div_le_div_right this
                omega
              omega)
          have h2 : getS s_c1 (muTriAddr sb a b) 7 = getS s_sr (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
          have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
          have h3 : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold SizeRedMod bEntryAddr fpSlotAddr muTriAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          have h4 : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 :=
            getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
          exact h1.trans (h2.trans (h3.trans h4))
        have hD_st_old : ∀ a < i, getS s_st (dEntryAddr sb a) 14 = D0 a := fun a ha => by
          have h1 : getS s_st (dEntryAddr sb a) 14 = getS s_c1 (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_st _ (by unfold dEntryAddr OFF_D; omega) (by
              unfold LovTestMod StoreRowMod fpSlotAddr dEntryAddr muTriAddr OFF_D OFF_FP_TB OFF_DIVTMP OFF_MU
              rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
          have h2 : getS s_c1 (dEntryAddr sb a) 14 = getS s_sr (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
          have h3 : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold SizeRedMod bEntryAddr fpSlotAddr dEntryAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
              rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
          have h4 : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 :=
            getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
          exact h1.trans (h2.trans (h3.trans h4))
        -- Prove `FPCholeskyInvGen` at `i + 1`!
        have hfix_sr : ∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B_sr ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hdisj => by
          rw [hoth_sr r hr (by omega)]; exact hfix r hr hdisj
        have hlow0_st : (1 : ℚ) ≤ G 0 * gsSqS B_sr 0 (by omega) sh2 := by
          by_cases hi0 : i = 0
          · subst hi0
            by_cases htp : trackPsi = 0
            · have hsh0 := P.hsh2_0 htp
              subst hsh0; rw [gsSqS_zero]
              have hpos : 0 < bD (gramMat B_sr) 1 := bD_gram_pos B_sr hchol_sr.hdet (by omega)
              have hgs0 : gsSqQ B_sr 0 (by omega) = (bD (gramMat B_sr) 1 : ℚ) := by
                rw [gsSqQ_eq_bD_div B_sr hchol_sr.hdet (by omega), bD_zero]; norm_num
              have h1 : (1 : ℚ) ≤ gsSqQ B_sr 0 (by omega) := by rw [hgs0]; exact_mod_cast (by omega : (1 : Int) ≤ bD (gramMat B_sr) 1)
              have hG0 := hchol_sr.hG_ge1 0
              calc (1 : ℚ) = 1 * 1 := by ring
                _ ≤ G 0 * gsSqQ B_sr 0 (by omega) := mul_le_mul hG0 h1 (by norm_num) (by linarith only [hG0])
            · have hge384 : (2 : Int) ^ 384 ≤ getS s_st (dEntryAddr sb 0) 14 := by
                by_contra hlt; exact hnot_early ⟨rfl, htp, not_le.mp hlt⟩
              rw [hD0_exact rfl] at hge384
              have hgs0 : gsSqQ B_sr 0 (by omega) = (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
                have := gsR_self B_sr hchol_sr.hdet (by omega : 0 < k)
                have hch := gsR_eq_cholesky B_sr (by omega : 0 < k) (by omega : 0 < k)
                simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
                rw [← this, hch]
              have hgeQ : (2 : ℚ) ^ 384 ≤ ((gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ * (2 : Int) ^ (384 - sh2) : Int) : ℚ) := by
                exact_mod_cast hge384
              have hdiv := (one_le_div hP_pos).mpr hgeQ
              rw [gram_shift_div_pow P.hsh2] at hdiv
              have h1 : (1 : ℚ) ≤ gsSqS B_sr 0 (by omega) sh2 := by unfold gsSqS; rw [hgs0]; exact hdiv
              have hG0 := hchol_sr.hG_ge1 0
              calc (1 : ℚ) = 1 * 1 := by ring
                _ ≤ G 0 * gsSqS B_sr 0 (by omega) sh2 := mul_le_mul hG0 h1 (by norm_num) (by linarith only [hG0])
          · exact hchol_sr.hlow0 (by omega)
        have hlov_and_Di : (1 ≤ i → gsSqS B_sr (i - 1) (by omega) sh2 * G (i - 1) ≤
              (136 / 100 : ℚ) * gsSqS B_sr i hik sh2 * G i) ∧
            |(getS s_st (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik sh2| ≤
              (G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik sh2 := by
          by_cases hi0 : i = 0
          · subst hi0; refine ⟨fun h => by omega, ?_⟩
            rw [hD0_exact rfl, gram_shift_div_pow P.hsh2]
            have hgs0 : gsSqS B_sr 0 hik sh2 = (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) / (2 : ℚ) ^ sh2 := by
              unfold gsSqS
              have := gsR_self B_sr hchol_sr.hdet hik
              have hch := gsR_eq_cholesky B_sr hik hik
              simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
              rw [← this, hch]
            have hgs0_nn : (0 : ℚ) ≤ (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) / (2 : ℚ) ^ sh2 :=
              hgs0 ▸ (gsSqS_pos B_sr hchol_sr.hdet hik sh2).le
            rw [hgs0, sub_self, abs_zero]
            exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol_sr.hG_ge1 0]) (by positivity)) (by positivity)) hgs0_nn
          · have hi1 : 1 ≤ i := by omega
            by_cases h_eq_lo : i = lo
            · subst h_eq_lo
              obtain ⟨hL_min, hL_gap⟩ := P.hlo_gap hi1 hihi
              have hL_le : L_lo_sq ≤ gsSqQ B_sr i hik := hL_min B_sr (sameRowLat_trans hlat_sr hlat) hfix_sr
              have hgs_im1_eq : gsSqS B_sr (i - 1) (by omega) sh2 = gsSqS B_init (i - 1) (by omega) sh2 := by
                have hb_init : ∀ t (ht : t < i), bStar B_sr t (by omega) = bStar B_init t (by omega) := by
                  intro t
                  induction t using Nat.strong_induction_on with
                  | ind t iht =>
                    intro ht; funext c
                    conv_lhs => rw [bStar]
                    conv_rhs => rw [bStar]
                    dsimp only
                    rw [congrFun (hfix_sr t (by omega) (Or.inl ht)) c]
                    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
                    have hrt : (fun r => (B_sr ⟨t, by omega⟩ r : ℚ)) = fun r => (B_init ⟨t, by omega⟩ r : ℚ) := by
                      funext r; rw [congrFun (hfix_sr t (by omega) (Or.inl ht)) r]
                    rw [iht u.val u.isLt (by omega), hrt]
                unfold gsSqS gsSqQ; rw [hb_init (i - 1) (by omega)]
              have hlov_lo : gsSqS B_sr (i - 1) (by omega) sh2 * G (i - 1) ≤
                  (136 / 100 : ℚ) * gsSqS B_sr i hik sh2 * G i := by
                rw [hgs_im1_eq]
                refine hL_gap.trans ?_
                have hGi_nn : 0 ≤ G i := by linarith only [hchol_sr.hG_ge1 i]
                unfold gsSqS
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hL_le (by positivity)) (by norm_num)) hGi_nn
              refine ⟨fun _ => hlov_lo, ?_⟩
              rw [hD_st]
              have hRi := hred1.2 hi1
              calc |(fpCholRShift G1 MU0 D0 i i : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik sh2|
                  ≤ (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) sh2 := hRi
                _ = (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ 384) * (gsSqS B_sr (i - 1) (by omega) sh2 * G (i - 1)) := by ring
                _ ≤ (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_sr i hik sh2 * G i) :=
                    mul_le_mul_of_nonneg_left hlov_lo (by positivity)
                _ = ((71 / 100 : ℚ) * (136 / 100 : ℚ)) * ((G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik sh2) := by ring
                _ ≤ 1 * ((G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik sh2) :=
                    mul_le_mul_of_nonneg_right (by norm_num)
                      (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol_sr.hG_ge1 i]) (by positivity)) (by positivity))
                        (gsSqS_pos B_sr hchol_sr.hdet hik sh2).le)
                _ = _ := one_mul _
            · have hnot_swap : ¬(100 * (fpCholRShift G1 MU0 D0 i i +
                  (((fpCholMUShift G1 MU0 D0 i (i - 1) * fpCholMUShift G1 MU0 D0 i (i - 1)) / (2 : Int) ^ 384) * D0 (i - 1)) / (2 : Int) ^ 384) <
                  99 * D0 (i - 1)) := hpass.resolve_left h_eq_lo
              have hge : 99 * D0 (i - 1) ≤ 100 * (fpCholRShift G1 MU0 D0 i i +
                  (((fpCholMUShift G1 MU0 D0 i (i - 1) * fpCholMUShift G1 MU0 D0 i (i - 1)) / (2 : Int) ^ 384) * D0 (i - 1)) / (2 : Int) ^ 384) :=
                not_lt.mp hnot_swap
              have hlov := fp_lovasz_sound_gen hchol_sr hi1 hik
                (by rw [P.hG_const i (by omega), P.hG_const (i - 1) (by omega)])
                (hred_sr (i - 1) (by omega)) (hred1.2 hi1) (hred1.1 (i - 1) (by omega)).2
                (delta_num := 99) (delta_den := 100) (by decide) (by decide) (by norm_num)
              obtain ⟨hlov_ok, hDi_ok⟩ := hlov.2 hge
              exact ⟨fun _ => hlov_ok, by rw [hD_st]; exact hDi_ok⟩
        have hchol_next : FPCholeskyInvGen B_sr (fun a b => getS s_st (muTriAddr sb a b) 7)
            (fun a => getS s_st (dEntryAddr sb a) 14) (i + 1) 384 sh2 (136 / 100) G := by
          refine ⟨by omega, hchol_sr.hdet, hchol_sr.halpha_ge, hchol_sr.halpha_le,
            hchol_sr.hG_ge1, hchol_sr.hG_mono, hchol_sr.hG_big, fun _ => hlow0_st, ?_, ?_, ?_, ?_⟩
          · intro a b ha hb
            by_cases hai : a < i
            · exact hchol_sr.hmu a b hai hb
            · have hae : a = i := by omega
              subst hae; exact hred_sr b hb
          · intro a ha
            by_cases hai : a + 1 < i
            · exact hchol_sr.hlov a hai
            · have hae : a = i - 1 := by omega
              subst hae
              have h1 := hlov_and_Di.1 (by omega)
              simpa only [show i - 1 + 1 = i by omega] using h1
          · intro a ha
            by_cases hai : a < i
            · rw [hD_st_old a hai]; exact hchol_sr.hD_err a hai
            · have hae : a = i := by omega
              subst hae; exact hlov_and_Di.2
          · intro a b ha hb
            by_cases hai : a < i
            · rw [hMU_st_old a hai b hb]; exact hchol_sr.hMU_err a b hai hb
            · have hae : a = i := by omega
              subst hae; rw [hMU_st b hb]; exact (hred1.1 b hb).2
        have hrowS_next : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_sr r hrk sh2 ≤ S1 ^ 2 := fun r hr hrk => by
          by_cases hri : r ≤ i
          · exact hrowS_sr r hri
          · have hreq : rowSqQ B_sr r hrk = rowSqQ B0 r hrk := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              refine Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r hrk (by omega)) c]
            unfold rowSqS; rw [hreq]; exact hrowS r hr hrk
        have hB190_next : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_sr ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190 := fun r hr hrk c => by
          by_cases hri : r = i
          · subst hri; exact h190_sr c
          · rw [congrFun (hoth_sr r hrk hri) c]; exact hB190 r hr hrk c
        refine ⟨by dsimp only [LLLMathInv]; rw [hB_st_eq]; exact ⟨sameRowLat_trans hlat_sr hlat, hdet_sr_abs, hfix_sr, hgs_sr_le, hrowS_next, hB190_next, hchol_next, hpsi_st⟩, ?_⟩
        rw [hB_st_eq, hphi_sr]

/-- **Headline Unified RV64IM-to-Math `0.99-LLL` Specification (`fpLLLRange_math_spec`):**
Works for ANY `[lo, hi) ⊆ [0, m) ⊆ [0, k)` (`1 ≤ k ≤ 65`), BOTH Step 0 (`sh2 = 0, trackPsi = 0`)
and Step 1 (`sh2 = 2*s_p, trackPsi = 1` with `PsiInv` + `D[0] < 2^384` early exit)! -/
theorem fpLLLRange_math_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi sh2 trackPsi p maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {psi_init : Nat → Nat}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (P : LLLMathParams m lo hi sh2 trackPsi p B_init M_sq S1 G_sqrt L_lo_sq G)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvGen B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 sh2 (136 / 100) G)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ M_sq)
    (hrow0 : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_init r hrk sh2 ≤ S1 ^ 2)
    (hB190_0 : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hpsi0 : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU s0 (sb + OFF_P_LIMBS) 4 = p ∧
      PsiInv B_init B_init (fun r => getU s0 (psiEntryAddr sb r) 4) psi_init p m)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 sh2)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 trackPsi) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi trackPsi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ((sf.getReg .x10 = 0#64 ∧
        LLLMathInv sb m lo hi sh2 trackPsi p B_init psi_init M_sq S1 G hi sf) ∨
       (sf.getReg .x10 = 1#64 ∧ trackPsi ≠ 0 ∧
        LLLEarlyInv sb m sh2 p B_init psi_init M_sq sf)) := by
  have hk65 := P.hk65; have hhi_m := P.hhi_m; have hm_k := P.hm_k; have hsb := mem.hsb_lt
  let C := lllMathContract (psi_init := psi_init) mem P
  refine fpLLLRange_spec_gen hslice hL hmy mem P.hk1 P.hk65 P.hlo_hi (by omega) P.hsh2 P.htp hret C ?_ ?_ ?_
    hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  · intro st hst
    have hBst : stateToMat sb m B_init st = B_init := by
      rw [← hB0_eq]; funext r c
      dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
        exact getS_congr fun w hw => hst _ (by unfold bEntryAddr OFF_PB0; omega) (by
          unfold bEntryAddr OFF_PB0 OFF_S0_STK; omega)
      · rfl
    have hlo65 : lo ≤ 65 := by have := P.hlo_hi; omega
    have hD_st : ∀ a < lo, getS st (dEntryAddr sb a) 14 = getS s0 (dEntryAddr sb a) 14 := fun a ha =>
      getS_congr fun w hw => hst _ (by unfold dEntryAddr OFF_D; omega) (by
        unfold dEntryAddr OFF_D OFF_S0_STK; omega)
    have hMU_st' : ∀ a < lo, ∀ b < a, getS st (muTriAddr sb a b) 7 = getS s0 (muTriAddr sb a b) 7 := fun a ha b hb => by
      have htri : a * (a - 1) / 2 + b < 2080 := by
        have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
        omega
      exact getS_congr fun w hw => hst _ (by unfold muTriAddr OFF_MU; omega) (by
        unfold muTriAddr OFF_MU OFF_S0_STK; omega)
    have hchol_st : FPCholeskyInvGen B_init (fun a b => getS st (muTriAddr sb a b) 7)
        (fun a => getS st (dEntryAddr sb a) 14) lo 384 sh2 (136 / 100) G :=
      ⟨hchol0.hi, hchol0.hdet, hchol0.halpha_ge, hchol0.halpha_le, hchol0.hG_ge1, hchol0.hG_mono, hchol0.hG_big,
        hchol0.hlow0, hchol0.hmu, hchol0.hlov,
        fun a ha => by rw [hD_st a ha]; exact hchol0.hD_err a ha,
        fun a b ha hb => by rw [hMU_st' a ha b hb]; exact hchol0.hMU_err a b ha hb⟩
    have hpsi_st : trackPsi ≠ 0 → 0 < p ∧ p < 2 ^ 144 ∧ getU st (sb + OFF_P_LIMBS) 4 = p ∧
        PsiInv B_init B_init (fun r => getU st (psiEntryAddr sb r) 4) psi_init p m := by
      intro htp
      obtain ⟨hp0, hplt, hpu, ⟨_, _, U, hUB, hUpsi⟩⟩ := hpsi0 htp
      have hpu' : getU st (sb + OFF_P_LIMBS) 4 = p :=
        (getU_congr fun w hw => hst _ (by unfold OFF_P_LIMBS; omega) (by
          unfold OFF_P_LIMBS OFF_S0_STK; omega)).trans hpu
      refine ⟨hp0, hplt, hpu', hp0, P.hm_k, U, hUB, fun r hr => ?_⟩
      have hpe : getU st (psiEntryAddr sb r) 4 = getU s0 (psiEntryAddr sb r) 4 :=
        getU_congr fun w hw => hst _ (by unfold psiEntryAddr OFF_PSI_ARR; omega) (by
          unfold psiEntryAddr OFF_PSI_ARR OFF_S0_STK; omega)
      dsimp only; rw [hpe]; exact hUpsi r hr
    refine ⟨?_, ?_⟩
    · dsimp only [C, lllMathContract, LLLMathInv]; rw [hBst]
      exact ⟨sameRowLat_refl B_init, rfl, fun _ _ _ => rfl, hgs0, hrow0, hB190_0, hchol_st, hpsi_st⟩
    · dsimp only [C, lllMathContract]; rw [hBst]; exact hpot0
  · intro st1 st2 hmem hE
    have hB : stateToMat sb m B_init st2 = stateToMat sb m B_init st1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hpsi : (fun r => getU st2 (psiEntryAddr sb r) 4) = fun r => getU st1 (psiEntryAddr sb r) 4 := by
      funext r; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    dsimp only [C, lllMathContract, LLLEarlyInv] at hE ⊢; rw [hB, hpsi]; exact hE
  · intro st1 st2 hmem hI
    have hB : stateToMat sb m B_init st2 = stateToMat sb m B_init st1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hMU : (fun a b => getS st2 (muTriAddr sb a b) 7) = fun a b => getS st1 (muTriAddr sb a b) 7 := by
      funext a b; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS st2 (dEntryAddr sb a) 14) = fun a => getS st1 (dEntryAddr sb a) 14 := by
      funext a; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hP : getU st2 (sb + OFF_P_LIMBS) 4 = getU st1 (sb + OFF_P_LIMBS) 4 :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hpsi : (fun r => getU st2 (psiEntryAddr sb r) 4) = fun r => getU st1 (psiEntryAddr sb r) 4 := by
      funext r; exact getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    dsimp only [C, lllMathContract, LLLMathInv] at hI ⊢; rw [hB, hMU, hD, hP, hpsi]; exact hI

end Submission.Step0

