import Submission.Tower.FullStep0Leaf
import Submission.Tower.FullStep0Math

/-!
# Step 0 `lo = 0` `fpLLLRange` with Prefix-Cap Preservation (`FullStep0Cap`)

Specializes `GenFPLLLBridge.lllMathContract` to Step 0 `j_postLLL(0, m)` (`lo = 0, hi = m,
sh2 = 0, trackPsi = 0, M_sq = 65 * 2^66, S1 = 2^65, G = fun _ => 1`) and adds the single
conjunct `∀ t ≤ jCap, gsSqQ B t ≤ B_cap`, preserved across every Lovász swap via
`FullStep0Math.step0_lovasz_swap_preserves_prefix_cap`!

Zero edits to `GenFPLLLBridge.lean`, zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

private theorem fsc_hM_S1 : (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ 66) / (2 : ℚ) ^ 0 ≤ ((2 : ℚ) ^ 65) ^ 2 := by
  simp only [pow_zero, div_one]; norm_num

private theorem fsc_hP_unred {k : Nat} (hk65 : k ≤ 65) :
    (7000 : ℚ) * 1 * 1 * (10 : ℚ) ^ k * (2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 384 := by
  have h10 : (10 : ℚ) ^ k ≤ (10 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
  have h10_217 : (10 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 217 := by
    have h3 : (10 : ℚ) ^ 3 ≤ (2 : ℚ) ^ 10 := by norm_num
    have h21 : ((10 : ℚ) ^ 3) ^ 21 ≤ ((2 : ℚ) ^ 10) ^ 21 := pow_le_pow_left₀ (by positivity) h3 21
    have h2 : (10 : ℚ) ^ 2 ≤ (2 : ℚ) ^ 7 := by norm_num
    calc (10 : ℚ) ^ 65 = (10 : ℚ) ^ 63 * (10 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 210 * (2 : ℚ) ^ 7 :=
        mul_le_mul (by simpa only [← pow_mul] using h21) h2 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 217 := by rw [← pow_add]
  have h7000 : (7000 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
  calc (7000 : ℚ) * 1 * 1 * (10 : ℚ) ^ k * (2 : ℚ) ^ 65
      ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 217 * (2 : ℚ) ^ 65 := by
        simp only [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h7000 (h10.trans h10_217) (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 295 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem fsc_hS1_sr {k : Nat} (hk65 : k ≤ 65) :
    (3 : ℚ) * (48 / 25 : ℚ) ^ k * 1 * (2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 190 := by
  have h65 : (48 / 25 : ℚ) ^ k ≤ (2 : ℚ) ^ 65 :=
    (pow_le_pow_right₀ (by norm_num) hk65).trans (pow_le_pow_left₀ (by positivity) (by norm_num : (48 / 25 : ℚ) ≤ 2) 65)
  have h3 : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
  calc (3 : ℚ) * (48 / 25 : ℚ) ^ k * 1 * (2 : ℚ) ^ 65
      ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * (2 : ℚ) ^ 65 := by
        simp only [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h65 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℚ) ^ 132 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 190 := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem fsc_bStar_eq_of_other {k i : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hoth : ∀ r (hr : r < k), r ≠ i → B1 ⟨r, hr⟩ = B2 ⟨r, hr⟩) :
    ∀ t (ht : t < i) (htk : t < k), bStar B1 t htk = bStar B2 t htk := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht htk; funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    have hrt : (fun r => (B1 ⟨t, htk⟩ r : ℚ)) = fun r => (B2 ⟨t, htk⟩ r : ℚ) := by
      funext r; rw [congrFun (hoth t htk (by omega)) r]
    rw [congrFun (hoth t htk (by omega)) c, hrt]
    congr 1; refine Finset.sum_congr rfl fun u _ => by rw [iht u.val u.isLt (by omega) (by omega)]

private theorem fsc_fpCholRShift_matches_def {k : Nat} (B : Fin k → Fin k → Int)
    (Gmat MU : Nat → Nat → Int) (D : Nat → Int) {i mode sh2 : Nat} (hi : i < k) (hmode : mode ≤ 1)
    (hG : ∀ j (hj : j < i + mode), Gmat i j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2)) :
    (∀ j (hj : j < i + mode), fpCholRShift Gmat MU D i j =
      gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2) -
        ∑ l ∈ Finset.range j,
          ((if j < i then MU j l else fpCholMUShift Gmat MU D i l) *
            fpCholRShift Gmat MU D i l) / ((2 : Int) ^ 384)) := fun j hj => by
  rw [fpCholRShift_eq, hG j hj]; rfl

private theorem fsc_srState_muRow_mk (r m : Nat → Int) (p l : Nat) :
    (SRState.mk r m p).muRow l = m l := rfl

private theorem bStar_eq_of_prefix_eq_fsc {k p : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hp : p ≤ k) (h : ∀ r (hr : r < k), r < p → B1 ⟨r, hr⟩ = B2 ⟨r, hr⟩) :
    ∀ t (ht : t < p), bStar B1 t (by omega) = bStar B2 t (by omega) := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht; funext c
    have h1 := row_eq_bStar_sum B1 (by omega : t < k) c
    have h2 := row_eq_bStar_sum B2 (by omega : t < k) c
    rw [congrFun (h t (by omega) ht) c] at h1
    have hsum : ∑ u : Fin t, gsMuQ B1 t u.val (by omega) (by omega) * bStar B1 u.val (by omega) c =
        ∑ u : Fin t, gsMuQ B2 t u.val (by omega) (by omega) * bStar B2 u.val (by omega) c := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hbs := ih u.val u.isLt (by omega)
      have hmu : gsMuQ B1 t u.val (by omega) (by omega) = gsMuQ B2 t u.val (by omega) (by omega) := by
        unfold gsMuQ; rw [hbs, show (fun r => (B1 ⟨t, by omega⟩ r : ℚ)) = fun r => (B2 ⟨t, by omega⟩ r : ℚ) from funext fun r => by rw [congrFun (h t (by omega) ht) r]]
      rw [hmu, hbs]
    linarith only [h1, h2, hsum]

private theorem fsc_swap_preserves_prefix_cap {k j i : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hi : 1 ≤ i) (hik : i < k)
    {B_cap : ℚ} (hcap : ∀ t (ht : t ≤ j) (htk : t < k), gsSqQ B t htk ≤ B_cap)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((991 : ℚ) / (1000 : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    ∀ t (ht : t ≤ j) (htk : t < k),
      gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t htk ≤ B_cap := by
  have hswap := (fp_swap_decreases_phi_and_preserves_max B hdet hi hik
    (d_num := 991) (d_den := 1000) (by decide) (by decide) hlt).2
  intro t ht htk
  by_cases htl : t < i - 1
  · rw [step0_gsSqQ_rowSwap_lt_eq hi hik htl]; exact hcap t ht htk
  · have hle := hswap t htk
    by_cases hteq : t = i - 1
    · subst hteq
      exact hle.trans (max_le (hcap (i - 1) ht (by omega)) (hcap (i - 1) ht (by omega)))
    · exact hle.trans (max_le (hcap (i - 1) (by omega) (by omega)) (hcap t ht htk))

/-- Specialized `LLLLoopContract` for Step 0 `j_postLLL(0, m)` preserving
`∀ t ≤ jCap, gsSqQ B t ≤ B_cap` across every Lovász swap! -/
private noncomputable def step0CapContract {regions : MemoryRegions} {image : Image}
    {k sb m jCap : Nat} {B_init : Fin k → Fin k → Int} {B_cap : ℚ}
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hmk : m ≤ k) :
    LLLLoopContract sb k 0 m 0 0 where
  Inv := fun i s =>
    LLLMathInv sb m 0 m 0 0 0 B_init (fun _ => 0) ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 65) (fun _ => 1) i s ∧
    (∀ t (ht : t ≤ jCap) (htk : t < k), gsSqQ (stateToMat sb m B_init s) t htk ≤ B_cap)
  pot := fun s => lllPot (lllPhi (gramMat (stateToMat sb m B_init s))).toNat
  Early := fun _ => False
  step_valid := by
    intro i s _ him hInv
    set M_sq : ℚ := (65 : ℚ) * (2 : ℚ) ^ 66
    set S1 : ℚ := (2 : ℚ) ^ 65
    set G : Nat → ℚ := fun _ => 1
    obtain ⟨⟨hlat, hdet_eq, hfix, hgs_le, hrowS, hB190, hchol, _⟩, hcap⟩ := hInv
    set B0 := stateToMat sb m B_init s
    set MU0 := fun a b => getS s (muTriAddr sb a b) 7
    set D0 := fun a => getS s (dEntryAddr sb a) 14
    have hik : i < k := by omega
    have hsb := mem.hsb_lt
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    have hP_unred := fsc_hP_unred hk65
    have hS1_sr := fsc_hS1_sr hk65
    have hS1_ge : (1 : ℚ) ≤ S1 := by norm_num
    have hS1_le : S1 ≤ (2 : ℚ) ^ 100 := by norm_num
    have hM_nn : (0 : ℚ) ≤ M_sq := by positivity
    have hGbig : (10000 : ℚ) * ((8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by
      have := hchol.hG_big; dsimp only [G] at this; linarith only [this]
    have hS1_sq : S1 ^ 2 ≤ (2 : ℚ) ^ 200 := by norm_num
    set G0 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B0 ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    have hG0_eq : ∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - 0) := by
      intro j hj; dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte, Nat.sub_zero]
      rw [stateToMat_gram_eq him (by omega) hmk]
    have hG0_gram : ∀ j (hj : j < i), G0 i j = gramMat B0 ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ 384 := by
      intro j hj; dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]
    have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => (fp_gen_D_pos hchol hj).2
    have hunred := fp_cholesky_unreduced_err_gen hchol hik (by decide) hS1_ge (le_refl 1) (by norm_num)
      (hrowS i him hik) (fpCholRShift G0 MU0 D0 i) (fpCholMUShift G0 MU0 D0 i)
      (fun j hj => by
        have h := fsc_fpCholRShift_matches_def B0 G0 MU0 D0 (mode := 0) (sh2 := 0) hik (by decide)
          (by simpa only [Nat.add_zero] using hG0_gram) j (by omega)
        simpa only [Nat.add_zero, hj, ↓reduceIte] using h)
      (fun _ _ => rfl)
    have hR0_bnd : ∀ j (hj : j < i), |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := by
      intro j hj
      have herr := (hunred j hj).1
      have hcs := gsRS_sq_le_rowSqS_mul_gsSqS B0 hik (by omega : j < k) 0
      have hgs_j_le : gsSqS B0 j (by omega) 0 ≤ S1 ^ 2 := by
        unfold gsSqS; exact (div_le_div_of_nonneg_right (by linarith only [hgs_le j (by omega), hM_nn] : gsSqQ B0 j (by omega) ≤ 65 * M_sq) (by positivity)).trans fsc_hM_S1
      have hgsR_le : |gsRS B0 i j hik (by omega) 0| ≤ S1 ^ 2 := by
        have hsq : (gsRS B0 i j hik (by omega) 0) ^ 2 ≤ (S1 ^ 2) ^ 2 :=
          hcs.trans (by rw [sq]; exact mul_le_mul (hrowS i him hik) hgs_j_le (gsSqS_pos B0 hchol.hdet (by omega) 0).le (sq_nonneg S1))
        have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (sq_nonneg S1)] at h
      have hsm : G j * 1 * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]; dsimp only [G]
        have h10 : (10 : ℚ) ^ j ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul : (10 : ℚ) ^ j * S1 ≤ (10 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10 (by linarith only [hS1_ge])
        have hnn : 0 ≤ (10 : ℚ) ^ k * S1 := by positivity
        have h1 : (10 : ℚ) ^ j * S1 ≤ (7000 : ℚ) * (10 : ℚ) ^ k * S1 := by
          have : (10 : ℚ) ^ j * S1 ≤ 1 * ((10 : ℚ) ^ k * S1) := by simpa only [one_mul] using hmul
          have h2 : 1 * ((10 : ℚ) ^ k * S1) ≤ 7000 * ((10 : ℚ) ^ k * S1) := mul_le_mul_of_nonneg_right (by norm_num) hnn
          linarith only [this, h2]
        have hP' : (7000 : ℚ) * (10 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384 := by simpa only [mul_one] using hP_unred
        simpa only [one_mul, mul_one] using h1.trans hP'
      have htri : |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B0 i j hik (by omega) 0| + |gsRS B0 i j hik (by omega) 0| := by
        have h := abs_add_le ((fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B0 i j hik (by omega) 0) (gsRS B0 i j hik (by omega) 0)
        rwa [sub_add_cancel] at h
      have hmul2 := mul_le_mul hsm hgs_j_le (gsSqS_pos B0 hchol.hdet (by omega) 0).le (by norm_num)
      linarith only [htri, herr, hmul2, hgsR_le]
    have hM0_bnd : ∀ j (hj : j < i), |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 240 := by
      intro j hj
      have herr := (hunred j hj).2
      have hmu_le : |gsMuQ B0 i j hik (by omega)| ≤ S1 * 1 * (6 / 5 : ℚ) ^ j := by
        have hgs_j := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
        have hr := fp_gen_gsRS_abs_le hchol hik hj (by linarith only [hS1_ge]) (by norm_num : (1 : ℚ) ≤ 1) (by norm_num : G j ≤ 1 ^ 2) (hrowS i him hik)
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hj 0, abs_mul, abs_of_pos hgs_j] at hr
        exact le_of_mul_le_mul_right hr hgs_j
      have h65 : (6 / 5 : ℚ) ^ j ≤ (48 / 25 : ℚ) ^ k :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h190 : S1 * 1 * (6 / 5 : ℚ) ^ j ≤ (2 : ℚ) ^ 190 := by
        calc S1 * 1 * (6 / 5 : ℚ) ^ j ≤ S1 * (48 / 25 : ℚ) ^ k := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h65 (by positivity)
          _ ≤ 3 * (48 / 25 : ℚ) ^ k * 1 * S1 := by
              have hnn : 0 ≤ (48 / 25 : ℚ) ^ k * S1 := by positivity
              rw [mul_one, mul_comm S1]; linarith only [hnn]
          _ ≤ (2 : ℚ) ^ 190 := hS1_sr
      have hsm : 4 * (G j * 1 * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]; dsimp only [G]
        have h10 : (10 : ℚ) ^ j ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul : (10 : ℚ) ^ j * S1 ≤ (10 : ℚ) ^ k * S1 := mul_le_mul_of_nonneg_right h10 (by positivity)
        rw [one_mul]; simp only [one_mul, mul_one] at hP_unred ⊢
        calc 4 * ((10 : ℚ) ^ j * S1) ≤ 7000 * ((10 : ℚ) ^ k * S1) := mul_le_mul (by norm_num) hmul (by positivity) (by norm_num)
          _ ≤ (2 : ℚ) ^ 384 := by linarith only [hP_unred]
      have htri : |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega)| + |gsMuQ B0 i j hik (by omega)| := by
        have h := abs_add_le ((fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega)) (gsMuQ B0 i j hik (by omega))
        rwa [sub_add_cancel] at h
      have h240 : (2 : ℚ) ^ 190 + 1 ≤ (2 : ℚ) ^ 240 := by norm_num
      linarith only [htri, herr, hsm, hmu_le, h190, h240]
    obtain ⟨hG0_fit, hT0_fit, hP0_fit, hM0_fit⟩ :=
      fpChol_all_fit hchol hik hk65 (by decide : 0 ≤ 1) (by decide : 0 ≤ 384) hS1_ge hS1_le (le_refl 1) (by norm_num)
        (fun r hr => hrowS r (by omega) (by omega)) G0 (by simpa only [Nat.add_zero] using hG0_gram) hR0_bnd hM0_bnd
    refine ⟨G0, MU0, D0, hG0_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
      by simpa only [Nat.add_zero] using hG0_fit,
      by simpa only [Nat.add_zero] using (fun j hj l hl => by have h := hT0_fit j hj l hl; simp only [hj, ↓reduceIte] at h; exact h),
      by simpa only [Nat.add_zero] using hP0_fit, hM0_fit, ?_⟩
    intro s_c0 hme_c0 hmuRow_c0
    have hB_c0 : ∀ r (hr : r ≤ i), ∀ c (hc : c < k), getS s_c0 (bEntryAddr sb k r c) 4 = B0 ⟨r, by omega⟩ ⟨c, hc⟩ := fun r hr c hc => by
      have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r ≤ 64 by omega) hk65; omega
      have h1 : getS s_c0 (bEntryAddr sb k r c) 4 = getS s (bEntryAddr sb k r c) 4 :=
        getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      rw [h1]; dsimp only [B0, stateToMat]; simp only [show r < m by omega, ↓reduceIte]
    let Bmat : Nat → Nat → Int := fun r c => if hr : r < k then if hc : c < k then B0 ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0
    let sr0 : SRState := { row := fun c => Bmat i c, muRow := fun l => getS s_c0 (muRowAddr sb l) 14, psiI := 0 }
    have hsr0_inv : FPSizeRedInvGen B0 B0 MU0 sr0.muRow i i 384 hik S1 (G k) 1 := by
      refine ⟨le_rfl, sameRowLat_refl B0, rfl, fun _ _ => rfl, fun _ ht1 ht2 => by omega, ?_, ?_⟩
      · intro l hl
        have hgs_l := gsSqS_pos B0 hchol.hdet (by omega : l < k) 0
        have hr := fp_gen_gsRS_abs_le hchol hik hl (by linarith only [hS1_ge]) (show (0 : ℚ) ≤ 1 by norm_num) (by norm_num : (1 : ℚ) ≤ 1 ^ 2) (hrowS i him hik)
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hl 0, abs_mul, abs_of_pos hgs_l] at hr
        have hmu_le : |gsMuQ B0 i l hik (by omega)| ≤ S1 * 1 * (6 / 5 : ℚ) ^ l := le_of_mul_le_mul_right hr hgs_l
        have hpow : (6 / 5 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [Nat.sub_self, pow_zero, one_mul]
        exact add_le_add (hmu_le.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) le_rfl
      · intro l hl
        dsimp only [sr0]; rw [hmuRow_c0 l hl]
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact (hunred l hl).2
    have hM_fit_i : (1 + (i : ℚ)) * M_sq ≤ ((2 : ℚ) ^ 190) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + i ≤ 65) : (1 + (i : ℚ)) ≤ 65) hM_nn).trans (by norm_num)
    have hS1_fit_i : 3 * (48 / 25 : ℚ) ^ i * 1 * S1 ≤ (2 : ℚ) ^ 190 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)) (by norm_num)) (by positivity)).trans hS1_sr
    obtain ⟨hsr_fit, B_sr, hlat_sr, hdet_sr, hphi_sr, hoth_sr, hrow_sr, hred_sr, hgs_sr, hrowSq_sr, h190_sr, hfin255_sr, _⟩ :=
      srLoopFn_sound_gen (B_init := B0) (psi_init := fun _ => 0) (trackPsi := 0) (p := 0) (G_sqrt := 1) (S1 := S1) (M_sq := M_sq)
        hchol him hmk hk65 hS1_ge (show (1 : ℚ) ≤ 1 from le_rfl) hP_unred hM_nn hgs_le
        (fun a ha => hB190 a (by omega) (by omega)) hS1_fit_i (hB190 i him hik) hM_fit_i
        Bmat (fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, ↓reduceDIte])
        (fun _ => 0) (fun h => absurd rfl h) sr0
        (fun c hc => by dsimp only [sr0, Bmat]; simp only [hik, hc, ↓reduceDIte])
        (fun _ => rfl) hsr0_inv
    refine ⟨Bmat, fun _ => 0, 0, sr0,
      fun r hr c hc => by rw [hB_c0 r hr c hc]; dsimp only [Bmat]; simp only [Nat.lt_of_le_of_lt hr hik, hc, ↓reduceDIte],
      fun h => absurd rfl h, fun _ _ => rfl, fun l _ => fsc_srState_muRow_mk _ _ _ l, fun h => absurd rfl h,
      fun _ => ⟨hsr_fit, hfin255_sr⟩, ?_⟩
    intro s_sr hs_i0 hs_i1
    have hB1_eq : stateToMat sb m B_init s_sr = B_sr := by
      funext r c
      by_cases hi0 : i = 0
      · subst hi0; rw [hs_i0 rfl]
        by_cases hr0 : r.val = 0
        · have := hrow_sr c.val c.isLt
          dsimp only [srLoopFn, sr0, Bmat] at this
          simp only [hik, c.isLt, ↓reduceDIte] at this
          rw [show r = ⟨0, hik⟩ from Fin.ext hr0]; exact this
        · exact hoth_sr r.val r.isLt hr0 ▸ rfl
      · obtain ⟨hme_sr, hrow_m, _⟩ := hs_i1 (by omega)
        by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases hri : r.val = i
          · rw [show r = ⟨i, hik⟩ from Fin.ext hri]; dsimp only; rw [hrow_m c.val c.isLt, hrow_sr c.val c.isLt]
          · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
            have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s_c0 (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
                rintro (h|h|h|h|h|⟨_, h⟩) <;> try omega
                · by_cases hlt : r.val < i
                  · have hmul1 := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega); rw [Nat.add_mul, Nat.one_mul] at hmul1; have := c.isLt; omega
                  · have hmul1 := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega); rw [Nat.add_mul, Nat.one_mul] at hmul1; omega)
            have h2 : getS s_c0 (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [h1, h2, congrFun (hoth_sr r.val r.isLt hri) c]; dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          rw [congrFun (hoth_sr r.val r.isLt (by omega)) c]; dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
    have hchol_sr : FPCholeskyInvGen B_sr MU0 D0 i 384 0 (136 / 100) G := by
      have hdet_sr' : (Matrix.of B_sr).det ≠ 0 := by rw [hdet_sr]; exact hchol.hdet
      have hb_sr := fsc_bStar_eq_of_other (B1 := B_sr) (B2 := B0) hoth_sr
      have hmu_sr : ∀ a b (ha : a < i) (hb : b < a), gsMuQ B_sr a b (by omega) (by omega) = gsMuQ B0 a b (by omega) (by omega) := fun a b ha hb => by
        unfold gsMuQ; rw [hb_sr b (by omega) (by omega)]
        have : (fun r => (B_sr ⟨a, by omega⟩ r : ℚ)) = fun r => (B0 ⟨a, by omega⟩ r : ℚ) := funext fun r => by rw [congrFun (hoth_sr a (by omega) (by omega)) r]
        rw [this]
      exact ⟨hchol.hi, hdet_sr', hchol.halpha_ge, hchol.halpha_le, hchol.hG_ge1, hchol.hG_mono, hchol.hG_big,
        fun hi0 => by unfold gsSqS; rw [hgs_sr 0 (by omega)]; exact hchol.hlow0 hi0,
        fun a b ha hb => by rw [hmu_sr a b ha hb]; exact hchol.hmu a b ha hb,
        fun a ha => by unfold gsSqS; rw [hgs_sr a (by omega), hgs_sr (a + 1) (by omega)]; exact hchol.hlov a ha,
        fun a ha => by unfold gsSqS; rw [hgs_sr a (by omega)]; exact hchol.hD_err a ha,
        fun a b ha hb => by rw [hmu_sr a b ha hb]; exact hchol.hMU_err a b ha hb⟩
    have hrowS_sr : ∀ r (hr : r ≤ i), rowSqS B_sr r (by omega) 0 ≤ S1 ^ 2 := fun r hr => by
      by_cases hri : r = i
      · subst hri; unfold rowSqS
        have h65 : (1 + (r : ℚ)) * M_sq ≤ 65 * M_sq := by
          have hr64 : (r : ℚ) ≤ 64 := Nat.cast_le.mpr (by omega : r ≤ 64)
          exact mul_le_mul_of_nonneg_right (by linarith only [hr64]) hM_nn
        exact (div_le_div_of_nonneg_right (hrowSq_sr.trans h65) (by positivity)).trans fsc_hM_S1
      · have hreq : rowSqQ B_sr r (by omega) = rowSqQ B0 r (by omega) := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r (by omega) hri) c]
        unfold rowSqS; rw [hreq]; exact hrowS r (by omega) (by omega)
    set G1 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B_sr ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ (384 - 0) := by
      intro j hj; dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte, Nat.sub_zero]
      rw [stateToMat_gram_eq him (by omega) hmk, hB1_eq]
    have hG1_gram : ∀ j (hj : j < i + 1), G1 i j = gramMat B_sr ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ 384 := by
      intro j hj; dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
    have hred1 := fp_cholesky_reduced_err_gen hchol_sr hik (by decide : 0 ≤ 384) hred_sr
      (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
      (fun j hj => fsc_fpCholRShift_matches_def B_sr G1 MU0 D0 (mode := 1) hik le_rfl hG1_gram j (by omega))
      (fun _ _ => rfl)
    have hR1_bnd : ∀ j (hj : j < i), |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := fun j hj => by
      have herr := (hred1.1 j hj).1
      have hgs_j : gsSqS B_sr j (by omega) 0 ≤ S1 ^ 2 := by
        unfold gsSqS; exact (div_le_div_of_nonneg_right (by rw [hgs_sr j (by omega)]; linarith only [hgs_le j (by omega), hM_nn] : gsSqQ B_sr j (by omega) ≤ 65 * M_sq) (by positivity)).trans fsc_hM_S1
      have hr_le : |gsRS B_sr i j hik (by omega) 0| ≤ S1 ^ 2 := by
        rw [gsRS_eq_mu_mul_gsSqS B_sr hchol_sr.hdet hik (by omega) hj 0, abs_mul, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0)]
        exact (mul_le_mul (hred_sr j hj) hgs_j (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by norm_num)).trans (by linarith only [sq_nonneg S1])
      have hsm : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]; dsimp only [G]; rw [one_mul]
        have h1 : (8 : ℚ) ^ j ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 := hchol_sr.hG_big; dsimp only [G] at h3; rw [one_mul] at h3
        have hk0 : (0 : ℚ) ≤ (8 : ℚ) ^ k := by positivity
        have h2 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 384 := by
          have h4 := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℚ) ≤ 10000) hk0
          rw [mul_one] at h4; exact h4.trans h3
        exact h1.trans h2
      have htri : |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B_sr i j hik (by omega) 0| + |gsRS B_sr i j hik (by omega) 0| := by
        have h := abs_add_le ((fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B_sr i j hik (by omega) 0) (gsRS B_sr i j hik (by omega) 0)
        rwa [sub_add_cancel] at h
      linarith only [htri, herr, mul_le_mul hsm hgs_j (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by norm_num), hr_le]
    have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
      have herr := (hred1.1 j hj).2
      have hsm : 4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]; dsimp only [G]; rw [one_mul]
        exact (mul_le_mul (by norm_num : (4 : ℚ) ≤ 10) (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ k)) (by positivity) (by norm_num)).trans (by linarith only [hGbig])
      have htri : |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega)| + |gsMuQ B_sr i j hik (by omega)| := by
        have h := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega)) (gsMuQ B_sr i j hik (by omega))
        rwa [sub_add_cancel] at h
      linarith only [htri, herr, hsm, hred_sr j hj]
    obtain ⟨hG1_fit, hT1_fit, hP1_fit, hM1_fit⟩ :=
      fpChol_all_fit hchol_sr hik hk65 le_rfl (by decide : 0 ≤ 384) hS1_ge hS1_le (le_refl 1) (by norm_num)
        hrowS_sr G1 hG1_gram hR1_bnd (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
    refine ⟨G1, hG1_eq, hG1_fit, hT1_fit, hP1_fit, hM1_fit, ?_⟩
    intro s_c1 hme_c1 _ _
    have hB_c1 : stateToMat sb m B_init s_c1 = B_sr := by
      rw [← hB1_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
        exact getS_congr fun w hw => hme_c1.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold CholMod bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      · rfl
    have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
      have h1 := hM1_one j hj; rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
      have h2 := rat_pow2_to_int_abs h1; have h3 := int_pow2_lt (a := 384) (b := 447) (by decide)
      exact ⟨(neg_lt_neg h3).le.trans h2.1, lt_of_le_of_lt h2.2 h3⟩
    have hlov_fit : 0 < i →
        let m_v := fpCholMUShift G1 MU0 D0 i (i - 1); let d_v := D0 (i - 1); let r_v := fpCholRShift G1 MU0 D0 i i;
        (-(2 ^ 895 : Int) ≤ (m_v * m_v) / (2 : Int) ^ 384 ∧ (m_v * m_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) ∧ 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ 99 * d_v ∧ 99 * d_v < 2 ^ 895) := by
      intro hlo_i m_v d_v r_v
      have hi1 : 1 ≤ i := by omega
      have hm1 := hM1_one (i - 1) (by omega); rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at hm1
      have hm_i := rat_pow2_to_int_abs hm1
      have hd_gs : gsSqS B_sr (i - 1) (by omega) 0 ≤ (2 : ℚ) ^ 200 := by
        unfold gsSqS; exact ((div_le_div_of_nonneg_right (by rw [hgs_sr (i - 1) (by omega)]; linarith only [hgs_le (i - 1) (by omega), hM_nn] : gsSqQ B_sr (i - 1) (by omega) ≤ 65 * M_sq) (by positivity)).trans fsc_hM_S1).trans hS1_sq
      have hd_q : |(d_v : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * (2 : ℚ) ^ 200 := by
        have herr := hchol_sr.hD_err (i - 1) (by omega)
        have hsm : G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ 384 ≤ 1 := by
          rw [div_le_one hP_pos]; dsimp only [G]; rw [one_mul]
          have h1 : (8 : ℚ) ^ (i - 1) ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 := hchol_sr.hG_big; dsimp only [G] at h3; rw [one_mul] at h3
          have hk0 : (0 : ℚ) ≤ (8 : ℚ) ^ k := by positivity
          have h2 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 384 := by
            have h4 := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℚ) ≤ 10000) hk0
            rw [mul_one] at h4; exact h4.trans h3
          exact h1.trans h2
        have htri := abs_add_le ((d_v : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr (i - 1) (by omega) 0) (gsSqS B_sr (i - 1) (by omega) 0)
        rw [sub_add_cancel, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0)] at htri
        linarith only [htri, herr, mul_le_mul hsm hd_gs (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by norm_num), hd_gs]
      have hd_i : -(2 ^ 585 : Int) ≤ d_v ∧ d_v ≤ 2 ^ 585 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hd_q
        exact rat_pow2_to_int_abs ((by rw [mul_comm 2, ← pow_succ, ← pow_add] : 2 * (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 585) ▸ hd_q)
      have hr_q : |(r_v : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * (2 : ℚ) ^ 200 := by
        have herr := hred1.2 hi1
        have hgs_i : gsSqS B_sr i hik 0 ≤ (2 : ℚ) ^ 200 := by
          unfold gsSqS; exact ((div_le_div_of_nonneg_right (by rw [hgs_sr i hik]; linarith only [hgs_le i hik, hM_nn] : gsSqQ B_sr i hik ≤ 65 * M_sq) (by positivity)).trans fsc_hM_S1).trans hS1_sq
        have hsm : (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) ≤ 1 := by
          have h1 : G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384 ≤ 1 := by
            rw [div_le_one hP_pos]; dsimp only [G]; rw [one_mul]
            have h1' : (8 : ℚ) ^ i ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have h3' := hchol_sr.hG_big; dsimp only [G] at h3'; rw [one_mul] at h3'
            have hk0 : (0 : ℚ) ≤ (8 : ℚ) ^ k := by positivity
            have h2' : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 384 := by
              have h4 := mul_le_mul_of_nonneg_left (by norm_num : (1 : ℚ) ≤ 10000) hk0
              rw [mul_one] at h4; exact h4.trans h3'
            exact h1'.trans h2'
          linarith only [h1]
        have htri := abs_add_le ((r_v : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0) (gsSqS B_sr i hik 0)
        rw [sub_add_cancel, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet hik 0)] at htri
        linarith only [htri, herr, mul_le_mul hsm hd_gs (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by norm_num), hgs_i]
      have hr_i : -(2 ^ 585 : Int) ≤ r_v ∧ r_v ≤ 2 ^ 585 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hr_q
        exact rat_pow2_to_int_abs ((by rw [mul_comm 2, ← pow_succ, ← pow_add] : 2 * (2 : ℚ) ^ 200 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 585) ▸ hr_q)
      have hpos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
      have ht1_i : -(2 ^ 384 : Int) ≤ (m_v * m_v) / (2 : Int) ^ 384 ∧ (m_v * m_v) / (2 : Int) ^ 384 ≤ 2 ^ 384 := by
        have hsq_le : m_v * m_v ≤ (2 : Int) ^ 384 * (2 : Int) ^ 384 := by
          rw [← abs_mul_abs_self]; exact mul_le_mul (abs_le.mpr hm_i) (abs_le.mpr hm_i) (abs_nonneg _) hpos.le
        exact ⟨le_trans (neg_nonpos.mpr hpos.le) (Int.ediv_nonneg (mul_self_nonneg _) hpos.le), Int.ediv_le_of_le_mul hpos hsq_le⟩
      have hmu2d_i : -(2 ^ 585 : Int) ≤ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ≤ 2 ^ 585 := by
        have hdp := hD0_pos (i - 1) (by omega)
        have hprod_le : ((m_v * m_v) / (2 : Int) ^ 384) * d_v ≤ (2 : Int) ^ 585 * (2 : Int) ^ 384 := by
          rw [mul_comm ((2 : Int) ^ 585)]; exact mul_le_mul ht1_i.2 hd_i.2 hdp.le hpos.le
        exact ⟨le_trans (neg_nonpos.mpr (pow_nonneg (by decide) 585)) (Int.ediv_nonneg (mul_nonneg (Int.ediv_nonneg (mul_self_nonneg _) hpos.le) hdp.le) hpos.le),
          Int.ediv_le_of_le_mul hpos hprod_le⟩
      have h384_lt := int_pow2_lt (a := 384) (b := 895) (by decide)
      have h585_lt := int_mul_pow2_lt (c := 200) (a := 585) (b := 895) (by decide) (by decide)
      have h585_nn : (0 : Int) ≤ (2 : Int) ^ 585 := pow_nonneg (by decide) 585
      have h1_585 : (2 : Int) ^ 585 < 2 ^ 895 := lt_of_le_of_lt (le_mul_of_one_le_left h585_nn (by decide)) h585_lt
      have h2_585 : (2 : Int) * (2 : Int) ^ 585 < 2 ^ 895 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (2 : Int) ≤ 200) h585_nn) h585_lt
      have h99_585 : (99 : Int) * (2 : Int) ^ 585 < 2 ^ 895 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (99 : Int) ≤ 200) h585_nn) h585_lt
      have hsum_lo : -(2 * (2 : Int) ^ 585) ≤ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 := by rw [two_mul, neg_add]; exact add_le_add hr_i.1 hmu2d_i.1
      have hsum_hi : r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ≤ 2 * (2 : Int) ^ 585 := by rw [two_mul]; exact add_le_add hr_i.2 hmu2d_i.2
      exact ⟨⟨(neg_lt_neg h384_lt).le.trans ht1_i.1, lt_of_le_of_lt ht1_i.2 h384_lt⟩,
        ⟨(neg_lt_neg h1_585).le.trans hmu2d_i.1, lt_of_le_of_lt hmu2d_i.2 h1_585⟩,
        ⟨(neg_lt_neg h2_585).le.trans hsum_lo, lt_of_le_of_lt hsum_hi h2_585⟩,
        ⟨(neg_lt_neg h585_lt).le.trans (by have := mul_le_mul_of_nonneg_left hsum_lo (by decide : (0 : Int) ≤ 100); rwa [mul_neg, ← mul_assoc] at this),
         lt_of_le_of_lt (by have := mul_le_mul_of_nonneg_left hsum_hi (by decide : (0 : Int) ≤ 100); rwa [← mul_assoc] at this) h585_lt⟩,
        ⟨(neg_lt_neg h99_585).le.trans (by have := mul_le_mul_of_nonneg_left hd_i.1 (by decide : (0 : Int) ≤ 99); rwa [mul_neg] at this),
         lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd_i.2 (by decide : (0 : Int) ≤ 99)) h99_585⟩⟩
    refine ⟨hlov_fit, hM1_447, fun _ h => absurd rfl h, ?_, ?_⟩
    · -- Swap branch: preserve `∀ t ≤ jCap, gsSqQ B t ≤ B_cap` via `step0_lovasz_swap_preserves_prefix_cap`!
      intro s_sw hlo_i hswap hme_sw hBsw _
      have hi1 : 1 ≤ i := by omega
      have hlov := fp_lovasz_sound_gen hchol_sr hi1 hik rfl (hred_sr (i - 1) (by omega)) (hred1.2 hi1) (hred1.1 (i - 1) (by omega)).2
        (delta_num := 99) (delta_den := 100) (by decide) (by decide) (by norm_num)
      have hfail := hlov.1 hswap
      have h991 : (((99 : Int) : ℚ) / ((100 : Int) : ℚ) + 1 / 1000) = ((991 : Nat) : ℚ) / ((1000 : Nat) : ℚ) := by norm_num
      have hfail_cap : gsSqQ B_sr i hik + gsMuQ B_sr i (i - 1) hik (by omega) ^ 2 * gsSqQ B_sr (i - 1) (by omega) <
          ((991 : ℚ) / (1000 : ℚ)) * gsSqQ B_sr (i - 1) (by omega) := by
        simpa only [gsSqS_zero, pow_zero, div_one, h991, Nat.cast_ofNat] using hfail
      have hfail' := hfail_cap
      have hsw_math := fp_swap_decreases_phi_and_preserves_max B_sr hchol_sr.hdet hi1 hik (by decide) (by decide) hfail'
      have hB_sw_eq : stateToMat sb m B_init s_sw = rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩ := by
        funext r c; by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases h1 : r.val = i - 1
          · rw [show r = ⟨i - 1, by omega⟩ from Fin.ext h1, (hBsw c.val c.isLt).1]; dsimp only [rowSwap]; rw [Equiv.swap_apply_left]
            have := congrFun (congrFun hB_c1 ⟨i, hik⟩) c; dsimp only [stateToMat] at this; simp only [him, ↓reduceIte] at this; exact this
          · by_cases h2 : r.val = i
            · rw [show r = ⟨i, hik⟩ from Fin.ext h2, (hBsw c.val c.isLt).2]; dsimp only [rowSwap]; rw [Equiv.swap_apply_right]
              have := congrFun (congrFun hB_c1 ⟨i - 1, by omega⟩) c; dsimp only [stateToMat] at this; simp only [show i - 1 < m by omega, ↓reduceIte] at this; exact this
            · have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
              have hne2 : r ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
              dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
              have heq_c1 : getS s_sw (bEntryAddr sb k r.val c.val) 4 = getS s_c1 (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun w hw => hme_sw _ (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                  unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr Step0.OFF_PB0 OFF_FP_TB OFF_DIVTMP
                  rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> try omega
                  · by_cases hlt : r.val < i - 1
                    · have hm := Nat.mul_le_mul_right k (show r.val + 1 ≤ i - 1 by omega); rw [Nat.add_mul, Nat.one_mul] at hm; have := c.isLt; omega
                    · have hm := Nat.mul_le_mul_right k (show i ≤ r.val by omega)
                      have hsub : (i - 1) * k + k = i * k := by
                        calc (i - 1) * k + k = ((i - 1) + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                          _ = i * k := by rw [Nat.sub_add_cancel hi1]
                      omega
                  · by_cases hlt : r.val < i
                    · have hm := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega); rw [Nat.add_mul, Nat.one_mul] at hm; have := c.isLt; omega
                    · have hm := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega); rw [Nat.add_mul, Nat.one_mul] at hm; omega)
              rw [heq_c1]; have := congrFun (congrFun hB_c1 r) c; dsimp only [stateToMat] at this; simp only [hrm, ↓reduceIte] at this; exact this
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : r ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [congrFun (hoth_sr r.val r.isLt (by omega)) c]; dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
      set B_sw := rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩
      have hne_sw : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hdet_sw_abs : |(Matrix.of B_sw).det| = |(Matrix.of B_init).det| := by
        rw [det_rowSwap B_sr hne_sw, abs_neg, hdet_sr, hdet_eq]
      have hdet_sw_nz : (Matrix.of B_sw).det ≠ 0 := by
        rw [det_rowSwap B_sr hne_sw]; exact neg_ne_zero.mpr hchol_sr.hdet
      have hMU_sw : ∀ a < i - 1, ∀ b < a, getS s_sw (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        have htri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
        have hi_k := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at hi_k
        have hi1_k := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at hi1_k
        have h1 : getS s_sw (muTriAddr sb a b) 7 = getS s_c1 (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_sw _ (by unfold muTriAddr OFF_MU; omega) (by unfold LovTestMod SwapRowsMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU Step0.OFF_PB0 OFF_FP_TB OFF_DIVTMP; rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
        have h2 : getS s_c1 (muTriAddr sb a b) 7 = getS s_sr (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 hi1
        have h3 : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP; rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hD_sw : ∀ a < i - 1, getS s_sw (dEntryAddr sb a) 14 = D0 a := fun a ha => by
        have hi_k := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at hi_k
        have hi1_k := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at hi1_k
        have h1 : getS s_sw (dEntryAddr sb a) 14 = getS s_c1 (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_sw _ (by unfold dEntryAddr OFF_D; omega) (by unfold LovTestMod SwapRowsMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D Step0.OFF_PB0 OFF_FP_TB OFF_DIVTMP; rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
        have h2 : getS s_c1 (dEntryAddr sb a) 14 = getS s_sr (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 hi1
        have h3 : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP; rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hb_sw_lt : ∀ t (ht : t < i - 1), bStar B_sw t (by omega) = bStar B_sr t (by omega) := by
        intro t ht
        exact bStar_eq_of_prefix_eq_fsc (by omega) (fun r hr hrl => by
          have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]) t ht
      have hsq_sw_lt : ∀ a (ha : a < i - 1), gsSqS B_sw a (by omega) 0 = gsSqS B_sr a (by omega) 0 := fun a ha => by unfold gsSqS gsSqQ; rw [hb_sw_lt a ha]
      have hmu_sw_lt : ∀ a b (ha : a < i - 1) (hb : b < a), gsMuQ B_sw a b (by omega) (by omega) = gsMuQ B_sr a b (by omega) (by omega) := fun a b ha hb => by
        unfold gsMuQ; rw [hb_sw_lt b (by omega)]
        have hne1 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have : (fun r => (B_sw ⟨a, by omega⟩ r : ℚ)) = fun r => (B_sr ⟨a, by omega⟩ r : ℚ) := funext fun r => by dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [this]
      have hchol_sw : FPCholeskyInvGen B_sw (fun a b => getS s_sw (muTriAddr sb a b) 7) (fun a => getS s_sw (dEntryAddr sb a) 14) (i - 1) 384 0 (136 / 100) G :=
        ⟨by omega, hdet_sw_nz, hchol_sr.halpha_ge, hchol_sr.halpha_le, hchol_sr.hG_ge1, hchol_sr.hG_mono, hchol_sr.hG_big,
          fun h0 => by rw [hsq_sw_lt 0 h0]; exact hchol_sr.hlow0 (by omega),
          fun a b ha hb => by rw [hmu_sw_lt a b ha hb]; exact hchol_sr.hmu a b (by omega) hb,
          fun a ha => by rw [hsq_sw_lt a (by omega), hsq_sw_lt (a + 1) ha]; exact hchol_sr.hlov a (by omega),
          fun a ha => by rw [hD_sw a ha, hsq_sw_lt a ha]; exact hchol_sr.hD_err a (by omega),
          fun a b ha hb => by rw [hMU_sw a ha b hb, hmu_sw_lt a b ha hb]; exact hchol_sr.hMU_err a b (by omega) hb⟩
      have hcap_sr : ∀ t (ht : t ≤ jCap) (htk : t < k), gsSqQ B_sr t htk ≤ B_cap := fun t ht htk => by rw [hgs_sr t htk]; exact hcap t ht htk
      have hcap_sw := fsc_swap_preserves_prefix_cap hchol_sr.hdet hi1 hik hcap_sr hfail_cap
      have hsw_sym : SameRowLat B_sw B_sr :=
        ⟨(sameRowLat_rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩).2,
         (sameRowLat_rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩).1⟩
      have hinv_sw : LLLMathInv sb m 0 m 0 0 0 B_init (fun _ => 0) M_sq S1 G (i - 1) s_sw := by
        dsimp only [LLLMathInv]; rw [hB_sw_eq]
        refine ⟨sameRowLat_trans hsw_sym (sameRowLat_trans hlat_sr hlat), hdet_sw_abs, ?_, ?_, ?_, ?_, hchol_sw, fun h => absurd rfl h⟩
        · intro r hr hd
          have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [hoth_sr r hr (by omega)]; exact hfix r hr hd
        · intro l hl
          exact (hsw_math.2 l hl).trans (max_le (by rw [hgs_sr (i - 1) (by omega)]; exact hgs_le (i - 1) (by omega)) (by rw [hgs_sr l hl]; exact hgs_le l hl))
        · intro r hr hrk
          by_cases h1 : r = i - 1
          · subst h1; unfold rowSqS
            rw [show rowSqQ B_sw (i - 1) hrk = rowSqQ B_sr i hik by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_left]]
            exact hrowS_sr i le_rfl
          · by_cases h2 : r = i
            · subst h2; unfold rowSqS
              rw [show rowSqQ B_sw r hrk = rowSqQ B_sr (r - 1) (by omega) by
                rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_right]]
              exact hrowS_sr (r - 1) (by omega)
            · unfold rowSqS
              rw [show rowSqQ B_sw r hrk = rowSqQ B0 r hrk by
                rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by
                  have hn1 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
                  have hn2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
                  dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, congrFun (hoth_sr r hrk h2) c]]
              exact hrowS r hr hrk
        · intro r hr hrk c
          by_cases h1 : r = i - 1
          · subst h1; dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_left]; exact h190_sr c
          · by_cases h2 : r = i
            · subst h2; dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_right, congrFun (hoth_sr (r - 1) (by omega) (by omega)) c]; exact hB190 (r - 1) (by omega) (by omega) c
            · have hn1 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
              have hn2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
              dsimp only [B_sw]; unfold rowSwap; rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, congrFun (hoth_sr r hrk h2) c]; exact hB190 r hr hrk c
      refine ⟨⟨hinv_sw, fun t ht htk => by rw [hB_sw_eq]; exact hcap_sw t ht htk⟩, ?_⟩
      rw [hB_sw_eq]
      have hpos_sw : 0 < lllPhi (gramMat B_sw) := lllPhi_pos B_sw hdet_sw_nz
      have hpos_0 : 0 < lllPhi (gramMat B0) := lllPhi_pos B0 hchol.hdet
      have hdrop_int : (1000 : Int) * lllPhi (gramMat B_sw) < 991 * lllPhi (gramMat B0) := by
        rw [← hphi_sr]; exact hsw_math.1
      exact lllPot_lt_of_drop (by omega) (by omega)
    · -- Pass branch: `stateToMat s_st = B_sr`, preserving `B_cap` trivially!
      intro s_st hpass hme_st hMU_st hD_st
      refine ⟨fun h => absurd rfl h.2.1, fun _ => ?_⟩
      have hB_st_eq : stateToMat sb m B_init s_st = B_sr := by
        rw [← hB_c1]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
        · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
          exact getS_congr fun w hw => hme_st _ (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold LovTestMod StoreRowMod bEntryAddr fpSlotAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D; rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
        · rfl
      have hMU_st_old : ∀ a < i, ∀ b < a, getS s_st (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        have ha_tri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
        have h1 : getS s_st (muTriAddr sb a b) 7 = getS s_c1 (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_st _ (by unfold muTriAddr OFF_MU; omega) (by
          unfold LovTestMod StoreRowMod fpSlotAddr muTriAddr dEntryAddr OFF_MU OFF_FP_TB OFF_DIVTMP OFF_D
          rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> try omega
          have hlt_idx : a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
            have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
              rcases a with _ | a'
              · decide
              · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (a' + 1)).two_dvd
                have h0' : (a' + 1) * a' = 2 * t := by simpa only [Nat.add_sub_cancel] using ht
                have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by
                  have hmul : (a' + 1) * (a' + 2) = (a' + 1) * a' + (a' + 1) * 2 := by ring
                  rw [hmul, h0']; ring
                rw [Nat.add_sub_cancel, h0', h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
            have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := Nat.div_le_div_right (by rw [Nat.mul_comm i (i - 1)]; exact Nat.mul_le_mul (by omega) (by omega))
            omega
          omega)
        have h2 : getS s_c1 (muTriAddr sb a b) 7 = getS s_sr (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
        have hm_i : i * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rwa [Nat.add_mul, Nat.one_mul] at this
        have ha_tri : a * (a - 1) / 2 + b < 2080 := by have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
        have h3 : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold SizeRedMod bEntryAddr fpSlotAddr muTriAddr psiEntryAddr OFF_MU Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP; rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 := getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hD_st_old : ∀ a < i, getS s_st (dEntryAddr sb a) 14 = D0 a := fun a ha => by
        have h1 : getS s_st (dEntryAddr sb a) 14 = getS s_c1 (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_st _ (by unfold dEntryAddr OFF_D; omega) (by unfold LovTestMod StoreRowMod fpSlotAddr dEntryAddr muTriAddr OFF_D OFF_FP_TB OFF_DIVTMP OFF_MU; rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
        have h2 : getS s_c1 (dEntryAddr sb a) 14 = getS s_sr (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
        have hm_i : i * k + k ≤ 65 * 65 := by
          have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rwa [Nat.add_mul, Nat.one_mul] at this
        have h3 : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold SizeRedMod bEntryAddr fpSlotAddr dEntryAddr psiEntryAddr OFF_D Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP; rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 := getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hlow0_st : (1 : ℚ) ≤ G 0 * gsSqS B_sr 0 (by omega) 0 := by
        by_cases hi0 : i = 0
        · subst hi0; rw [gsSqS_zero]; dsimp only [G]; rw [one_mul]
          have hpos : 0 < bD (gramMat B_sr) 1 := bD_gram_pos B_sr hchol_sr.hdet (by omega)
          rw [gsSqQ_eq_bD_div B_sr hchol_sr.hdet (by omega), bD_zero]; norm_num; exact_mod_cast (by omega : (1 : Int) ≤ bD (gramMat B_sr) 1)
        · exact hchol_sr.hlow0 (by omega)
      have hlov_and_Di : (1 ≤ i → gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i) ∧
          |(getS s_st (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0| ≤ (G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0 := by
        by_cases hi0 : i = 0
        · subst hi0; refine ⟨fun h => by omega, ?_⟩
          rw [hD_st]
          have h0 := fsc_fpCholRShift_matches_def B_sr G1 MU0 D0 (mode := 1) (sh2 := 0) hik le_rfl hG1_gram 0 (by decide)
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
          rw [h0]; simp only [gsSqS_zero, pow_zero, div_one, Nat.sub_zero]
          have hgs0 : gsSqQ B_sr 0 hik = (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
            have := gsR_self B_sr hchol_sr.hdet hik; have hch := gsR_eq_cholesky B_sr hik hik
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch; rw [← this, hch]
          rw [hgs0, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ hP_pos.ne', sub_self, abs_zero]
          exact mul_nonneg (by positivity) (hgs0 ▸ (bStar_props B_sr hchol_sr.hdet 0 hik).2.1.le)
        · have hi1 : 1 ≤ i := by omega
          rcases hpass with h | hnot_swap
          · omega
          · have hge := not_lt.mp hnot_swap
            have hlov := fp_lovasz_sound_gen hchol_sr hi1 hik rfl (hred_sr (i - 1) (by omega)) (hred1.2 hi1) (hred1.1 (i - 1) (by omega)).2
              (delta_num := 99) (delta_den := 100) (by decide) (by decide) (by norm_num)
            obtain ⟨hlov_ok, hDi_ok⟩ := hlov.2 hge
            exact ⟨fun _ => hlov_ok, by rw [hD_st]; exact hDi_ok⟩
      have hchol_next : FPCholeskyInvGen B_sr (fun a b => getS s_st (muTriAddr sb a b) 7) (fun a => getS s_st (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) G :=
        ⟨by omega, hchol_sr.hdet, hchol_sr.halpha_ge, hchol_sr.halpha_le, hchol_sr.hG_ge1, hchol_sr.hG_mono, hchol_sr.hG_big, fun _ => hlow0_st,
          fun a b ha hb => by
            by_cases hai : a < i
            · exact hchol_sr.hmu a b hai hb
            · have hae : a = i := by omega
              subst hae; exact hred_sr b hb,
          fun a ha => by
            by_cases hai : a + 1 < i
            · exact hchol_sr.hlov a hai
            · have hae : a = i - 1 := by omega
              subst hae; simpa only [show i - 1 + 1 = i by omega] using hlov_and_Di.1 (by omega),
          fun a ha => by
            by_cases hai : a < i
            · rw [hD_st_old a hai]; exact hchol_sr.hD_err a hai
            · have hae : a = i := by omega
              subst hae; exact hlov_and_Di.2,
          fun a b ha hb => by
            by_cases hai : a < i
            · rw [hMU_st_old a hai b hb]; exact hchol_sr.hMU_err a b hai hb
            · have hae : a = i := by omega
              subst hae; rw [hMU_st b hb]; exact (hred1.1 b hb).2⟩
      have hinv_next : LLLMathInv sb m 0 m 0 0 0 B_init (fun _ => 0) M_sq S1 G (i + 1) s_st := by
        dsimp only [LLLMathInv]; rw [hB_st_eq]
        refine ⟨sameRowLat_trans hlat_sr hlat, by rw [hdet_sr, hdet_eq],
          fun r hr hd => by rw [hoth_sr r hr (by omega)]; exact hfix r hr hd,
          fun l hl => by rw [hgs_sr l hl]; exact hgs_le l hl, ?_, ?_, hchol_next, fun h => absurd rfl h⟩
        · intro r hr hrk
          by_cases hri : r ≤ i
          · exact hrowS_sr r hri
          · unfold rowSqS
            rw [show rowSqQ B_sr r hrk = rowSqQ B0 r hrk by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r hrk (by omega)) c]]
            exact hrowS r hr hrk
        · intro r hr hrk c
          by_cases hri : r = i
          · subst hri; exact h190_sr c
          · rw [congrFun (hoth_sr r hrk hri) c]; exact hB190 r hr hrk c
      exact ⟨⟨hinv_next, fun t ht htk => by rw [hB_st_eq, hgs_sr t htk]; exact hcap t ht htk⟩, by rw [hB_st_eq, hphi_sr]⟩

/-- Step-0 `fpLLLRange(sb, k, 0, m, 0, 0)` preserving `∀ t ≤ jCap, gsSqQ B t ≤ B_cap`! -/
theorem fpLLLRange_step0_lo0_cap {regions : MemoryRegions} {image : Image}
    {myBase sb k m jCap maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {B_cap : ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hm_k : m ≤ k)
    (hdet : (Matrix.of B_init).det ≠ 0)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66)
    (hrow0 : ∀ r (_hr : r < m) (hrk : r < k), rowSqS B_init r hrk 0 ≤ ((2 : ℚ) ^ 65) ^ 2)
    (hB190_0 : ∀ r (_hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hcap0 : ∀ t (_ht : t ≤ jCap) (htk : t < k), gsSqQ B_init t htk ≤ B_cap)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = 0#64) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 m)
    (hx14 : s0.getReg .x14 = 0#64) (hx15 : s0.getReg .x15 = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + m) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + m) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k 0 m 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      LLLMathInv sb m 0 m 0 0 0 B_init (fun _ => 0)
        ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 65) (fun _ => 1) m sf ∧
      (∀ t (_ht : t ≤ jCap) (htk : t < k), gsSqQ (stateToMat sb m B_init sf) t htk ≤ B_cap) := by
  have hsb := mem.hsb_lt
  let C := step0CapContract (jCap := jCap) (B_cap := B_cap) (B_init := B_init) mem hk1 hk65 hm_k
  obtain ⟨sf, r, hpc', hm', hcs', hout⟩ :=
    fpLLLRange_spec_gen hslice hL hmy mem hk1 hk65 (Nat.zero_le m) (by omega) (by decide) (by decide) hret C
      (fun st hst => by
        have hBst : stateToMat sb m B_init st = B_init := by
          rw [← hB0_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
          · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
            exact getS_congr fun w hw => hst _ (by unfold bEntryAddr Step0.OFF_PB0; omega) (by unfold bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
          · rfl
        have hchol0 : FPCholeskyInvGen B_init (fun a b => getS st (muTriAddr sb a b) 7) (fun a => getS st (dEntryAddr sb a) 14) 0 384 0 (136 / 100) (fun _ => 1) :=
          ⟨Nat.zero_le k, hdet, by norm_num, by norm_num, fun _ => le_rfl, fun _ _ _ => le_rfl,
            by
              have h1 : (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
              have h2 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]
              calc (1 : ℚ) * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 195 * (2 : ℚ) ^ 14 := by rw [one_mul]; exact mul_le_mul (h2 ▸ h1) (by norm_num) (by positivity) (by positivity)
                _ = (2 : ℚ) ^ 209 := by rw [← pow_add]
                _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide),
            fun h => absurd h (Nat.lt_irrefl 0), fun _ _ h => absurd h (Nat.not_lt_zero _),
            fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
        dsimp only [C, step0CapContract]
        refine ⟨⟨?_, fun t ht htk => by rw [hBst]; exact hcap0 t ht htk⟩, ?_⟩
        · dsimp only [LLLMathInv]; rw [hBst]
          exact ⟨sameRowLat_refl B_init, rfl, fun _ _ _ => rfl, hgs0, hrow0, hB190_0, hchol0, fun h => absurd rfl h⟩
        · exact hBst.symm ▸ hpot0)
      (fun _ _ _ h => h)
      (fun s1 s2 hme h => by
        dsimp only [C, step0CapContract] at h ⊢
        have hBeq : stateToMat sb m B_init s2 = stateToMat sb m B_init s1 := by
          funext r c; dsimp only [stateToMat]; split_ifs
          · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]
          · rfl
        have hMueq : ∀ a b, getS s2 (muTriAddr sb a b) 7 = getS s1 (muTriAddr sb a b) 7 := fun _ _ =>
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]
        have hDeq : ∀ a, getS s2 (dEntryAddr sb a) 14 = getS s1 (dEntryAddr sb a) 14 := fun _ =>
          getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme]
        have hI : LLLMathInv sb m 0 m 0 0 0 B_init (fun _ => 0) ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 65) (fun _ => 1) m s2 := by
          dsimp only [LLLMathInv] at h ⊢
          rw [hBeq]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := h.1
          exact ⟨h1, h2, h3, h4, h5, h6,
            ⟨h7.hi, h7.hdet, h7.halpha_ge, h7.halpha_le, h7.hG_ge1, h7.hG_mono, h7.hG_big,
             h7.hlow0, h7.hmu, h7.hlov,
             fun a ha => by rw [hDeq a]; exact h7.hD_err a ha,
             fun a b ha hb => by rw [hMueq a b]; exact h7.hMU_err a b ha hb⟩,
            fun h' => absurd rfl h'⟩
        exact ⟨hI, fun t ht htk => by rw [hBeq]; exact h.2 t ht htk⟩)
      hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  dsimp only [C, step0CapContract] at hout
  rcases hout with ⟨hx10', hInv, hcap'⟩ | ⟨_, _, hF⟩
  · exact ⟨sf, r.mono (Nat.sub_zero _).le (Nat.sub_zero _).le, hpc', hm', hcs', hx10', hInv, hcap'⟩
  · exact False.elim hF

end Submission.Tower
