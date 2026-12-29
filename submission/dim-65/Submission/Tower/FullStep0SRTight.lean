import Submission.Tower.FullStep0TightOps

/-!
# Tight Step 0 `fpSizeRedRng` Wrapper (`FullStep0SRTight`)

Wraps `fpSizeRedRng_spec` using `FPCholeskyInvTight`, `srLoopFn_sound_tight`,
`fp_cholesky_unreduced_err_tight`, `fp_cholesky_reduced_err_tight`, and `fpChol_all_fit_tight`
(`M_sq = 2^302`, `S1 = 2^156`, `G_hi ∈ [1, 2^40]`, `G_sqrt = 2^20`, **0 RV64IM changes**).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

private theorem fssrt_gram_zero {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hi : i < k) (hj : j < k) :
    (fun a b => if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0) i j =
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ 384 := by
  simp only [hi, hj, ↓reduceDIte]

private theorem fssrt_tri_lt {a b i j : Nat} (ha : a < i) (hb : b < a) :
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

/-- Tight invariant for `fpSizeRedRng(sb, k, lo, hi)` (`M_sq = 2^302`, `S1 = 2^156`). -/
def SizeRedRngInvTight (sb k m lo hi : Nat) (hhi : hi ≤ m) (hmk : m ≤ k)
    (B_init : Fin k → Fin k → Int) (G : Nat → ℚ) (i : Nat) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  lo ≤ i ∧ i ≤ hi ∧
  SameRowLat B B_init ∧
  (Matrix.of B).det = (Matrix.of B_init).det ∧
  (∀ r (hr : r < k), (r < lo ∨ i ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
  (∀ r (hr : r < m) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, Nat.lt_of_lt_of_le hr hmk⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 302) ∧
  (∀ r (_hr : r < m) (hrk : r < k), rowSqS B r hrk 0 ≤ ((2 : ℚ) ^ 156) ^ 2) ∧
  (∀ r (_hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  (∀ a (ha : a < hi), (1 : ℚ) ≤ G a * gsSqS B a (by omega) 0) ∧
  (∀ a (ha : a + 1 < hi), gsSqS B a (by omega) 0 * G a ≤
    (136 / 100 : ℚ) * gsSqS B (a + 1) (by omega) 0 * G (a + 1)) ∧
  (∀ r (hr : r < k), r < i → ∃ c : Fin k → Int, (∀ j : Fin k, r < j.val → c j = 0) ∧
    ∀ col : Fin k, B ⟨r, hr⟩ col = ∑ j : Fin k, c j * B_init j col) ∧
  FPCholeskyInvTight B (fun a b => getS s (muTriAddr sb a b) 7)
    (fun a => getS s (dEntryAddr sb a) 14) i 384 0 (136 / 100) G

/-- Tight `fpSizeRedRng(sb, k, lo, hi)` specification (`M_sq = 2^302`, `S1 = 2^156`, `G k ≤ 2^40`). -/
theorem step0_fpSizeRedRng_tight {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpSizeRedRngCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 46 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hG_le : G k ≤ (2 : ℚ) ^ 46)
    (hInv0 : SizeRedRngInvTight sb k m lo hi hhi_m hm_k B_init G lo s0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf ((hi - lo) * SR_RNG_ROW_CYC + 50) ((hi - lo) * SR_RNG_ROW_CYC + 50) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SizeRedRngMod sb k lo hi) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SizeRedRngInvTight sb k m lo hi hhi_m hm_k B_init G hi sf := by
  have P := step0_lllTightParams (B_init := B_init) (lo := 0) (hi := 0) (L_lo_sq := 0) (G_hi := (2 : ℚ) ^ 46)
    hk1 hk65 (Nat.zero_le 0) (Nat.zero_le m) hm_k
    (by positivity) le_rfl
    (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0))
  set S1 : ℚ := (2 : ℚ) ^ 156
  set G_sqrt : ℚ := (2 : ℚ) ^ 23
  have hGsq_G : G k ≤ G_sqrt ^ 2 := hG_le.trans_eq (by dsimp only [G_sqrt]; rw [← pow_mul])
  have hP_unred_G : 6000 * G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384 := by
    have h92 : (9 / 2 : ℚ) ^ k ≤ (2 : ℚ) ^ 143 := by
      have h10 : ((9 / 2 : ℚ) ^ 5) ≤ (2 : ℚ) ^ 11 := by norm_num
      have h13 := pow_le_pow_left₀ (by positivity) h10 13
      rw [← pow_mul, ← pow_mul] at h13
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) hk65).trans h13
    have hGk_nn : 0 ≤ G k := by
      have := hInv0.2.2.2.2.2.2.2.2.2.2.2.2.hG_ge1 k; linarith only [this]
    dsimp only [G_sqrt, S1]
    calc 6000 * G k * (2 : ℚ) ^ 23 * (9 / 2 : ℚ) ^ k * (2 : ℚ) ^ 156
        ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 46 * (2 : ℚ) ^ 23 * (2 : ℚ) ^ 143 * (2 : ℚ) ^ 156 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul ?_ h92 (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by norm_num) hG_le hGk_nn (by positivity)
      _ = (2 : ℚ) ^ 381 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsb := mem.hsb_lt
  have hinv_mem : ∀ i s1 s2, s1.mem = s2.mem →
      SizeRedRngInvTight sb k m lo hi hhi_m hm_k B_init G i s1 →
      SizeRedRngInvTight sb k m lo hi hhi_m hm_k B_init G i s2 := fun _ s1 s2 hmem hI => by
    dsimp only [SizeRedRngInvTight] at hI ⊢
    have hB : stateToMat sb m B_init s2 = stateToMat sb m B_init s1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hM : (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 :=
      funext fun a => funext fun b => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 :=
      funext fun a => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    rw [hB, hM, hD]
    exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
      fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (hI.2.2.2.2.2.1 r hr c hc),
      hI.2.2.2.2.2.2⟩
  let C : SizeRedRngContract sb k lo hi :=
    { Inv := SizeRedRngInvTight sb k m lo hi hhi_m hm_k B_init G
      inv_mem := hinv_mem
      step_row := fun i s hloi hihi hI => by
        have him : i < m := Nat.lt_of_lt_of_le hihi hhi_m
        have hik : i < k := Nat.lt_of_lt_of_le him hm_k
        obtain ⟨_, _, hlat, hdet_eq, hfix, hB_mem, hgs_le, hrowS, hB156, hlow_all, hlov_all, hspan, hchol⟩ := hI
        set B0 := stateToMat sb m B_init s
        set MU0 : Nat → Nat → Int := fun a b => getS s (muTriAddr sb a b) 7
        set D0 : Nat → Int := fun a => getS s (dEntryAddr sb a) 14
        have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
          have herr := hchol.hD_err j hj
          have hgp := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
          have hsm : G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
            rw [div_le_div_iff₀ hP_pos (by norm_num)]
            have hmul := mul_le_mul (hchol.hG_le j (by omega))
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k))
              (by positivity) (by linarith only [hchol.hG_ge1 k])
            linarith only [hmul, hchol.hG_big]
          have hlo : (9999 / 10000 : ℚ) * gsSqS B0 j (by omega) 0 ≤ (D0 j : ℚ) / (2 : ℚ) ^ 384 := by
            linarith only [(abs_le.mp herr).1, mul_le_mul_of_nonneg_right hsm hgp.le]
          exact_mod_cast (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
        set G0 : Nat → Nat → Int := fun a b =>
          if ha : a < k then if hb : b < k then gramMat B0 ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
        have hG0_eq : ∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
          dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]
          rw [stateToMat_gram_eq him (by omega) hm_k]
        have hunred := fp_cholesky_unreduced_err_tight hchol hik (by decide : 0 ≤ 384) P.hS1_ge P.hGsq_ge
          hGsq_G (hrowS i him hik)
          (fpCholRShift G0 MU0 D0 i) (fpCholMUShift G0 MU0 D0 i)
          (fun j hj => by
            have h := fpCholRShift_eq G0 MU0 D0 i j
            rw [h]; congr 1
            rw [show G0 i j = gramMat B0 ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ 384 from fssrt_gram_zero B0 hik (by omega)]
            simp only [hj, ↓reduceIte, FP_P])
          (fun _ _ => rfl)
        have hG_prod_le : ∀ j (hj : j < i), G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384 ≤ 1 / 6000 := fun j hj => by
          rw [div_le_div_iff₀ hP_pos (by norm_num)]
          have h1 : G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 ≤ G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith only [P.hS1_ge])
            refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 9 / 2) (by omega : j ≤ k))
              (by positivity) (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge]))
            exact mul_le_mul_of_nonneg_right (hchol.hG_le j (by omega)) (by linarith only [P.hGsq_ge])
          calc G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 * 6000
              ≤ G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 * 6000 := mul_le_mul_of_nonneg_right h1 (by norm_num)
            _ = 6000 * G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 := by ring
            _ ≤ 1 * (2 : ℚ) ^ 384 := by rw [one_mul]; exact hP_unred_G
        have hM0_255 : ∀ j (hj : j < i), |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 255 := fun j hj => by
          have herr := (hunred j hj).2
          have hmu_b : |gsMuQ B0 i j hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ i := by
            have hcs := t_gen_gsRS_abs_le hchol
              hik hj (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
              ((hchol.hG_le j (by omega)).trans hGsq_G) (hrowS i him hik)
            have hgp := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
            rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hj 0, abs_mul, abs_of_pos hgp] at hcs
            have h1 := le_of_mul_le_mul_right hcs hgp
            exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) (by omega : j ≤ i))
              (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])))
          have htri := abs_add_le ((fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega))
            (gsMuQ B0 i j hik (by omega))
          rw [sub_add_cancel] at htri
          have h1 : S1 * G_sqrt * (6 / 5 : ℚ) ^ i ≤ (2 : ℚ) ^ 244 := by
            have h65 : (6 / 5 : ℚ) ^ i ≤ (2 : ℚ) ^ 65 :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) (by omega : i ≤ 65)).trans
                (pow_le_pow_left₀ (by norm_num) (by norm_num : (6 / 5 : ℚ) ≤ 2) 65)
            dsimp only [S1, G_sqrt]
            calc (2 : ℚ) ^ 156 * (2 : ℚ) ^ 23 * (6 / 5 : ℚ) ^ i
                ≤ (2 : ℚ) ^ 156 * (2 : ℚ) ^ 23 * (2 : ℚ) ^ 65 := mul_le_mul_of_nonneg_left h65 (by positivity)
              _ = (2 : ℚ) ^ 244 := by rw [← pow_add, ← pow_add]
          linarith only [htri, herr, hG_prod_le j hj, hmu_b, h1, (by norm_num : (3 : ℚ) * (1 / 6000) + (2 : ℚ) ^ 244 ≤ (2 : ℚ) ^ 255)]
        have hgsS_le : ∀ l (hl : l < i), gsSqS B0 l (by omega) 0 ≤ S1 ^ 2 := fun l hl => by
          unfold gsSqS; rw [pow_zero, div_one]
          exact (hgs_le l (by omega)).trans (by dsimp only [S1]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide))
        obtain ⟨hG0_fit, hT0_fit, hP0_fit, hM0_fit⟩ :=
          fpChol_all_fit_tight hchol hik hk65 (Nat.zero_le 1) (by decide : 0 ≤ 384) P.hS1_ge P.hS1_le
            (fun r hr => hrowS r (by omega) (by omega)) hgsS_le G0
            (fun j hj => by simp only [Nat.sub_zero]; exact fssrt_gram_zero B0 hik (by omega))
            (fun j hj => (hunred j hj).1.trans (mul_le_of_le_one_left (gsSqS_pos B0 hchol.hdet (by omega) 0).le ((hG_prod_le j hj).trans (by norm_num))))
            (fun j hj => (hunred j hj).2.trans (by linarith only [hG_prod_le j hj]))
            hM0_255
        let Bmat : Nat → Nat → Int := fun r c => if h : r < k ∧ c < k then B0 ⟨r, h.1⟩ ⟨c, h.2⟩ else 0
        let sr0 : SRState := { row := fun c => if hc : c < k then B0 ⟨i, hik⟩ ⟨c, hc⟩ else 0,
                               muRow := fpCholMUShift G0 MU0 D0 i, psiI := 0 }
        have hsri0 : FPSizeRedInvTight B0 B0 MU0 sr0.muRow i i 384 hik S1 (G k) G_sqrt :=
          { hrem := le_rfl, hlat := sameRowLat_refl B0, hdet := rfl, hpref := fun _ _ => rfl
            hred := fun _ ht1 ht2 => absurd (lt_of_le_of_lt ht1 ht2) (Nat.lt_irrefl _)
            hmag := fun l hl => by
              simp only [Nat.sub_self, pow_zero, one_mul]
              have hcs := t_gen_gsRS_abs_le hchol
                hik hl (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
                ((hchol.hG_le l (by omega)).trans hGsq_G) (hrowS i him hik)
              have hgp := gsSqS_pos B0 hchol.hdet (by omega : l < k) 0
              rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hl 0, abs_mul, abs_of_pos hgp] at hcs
              have h1 := (le_of_mul_le_mul_right hcs hgp).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 6 / 5) (by omega : l ≤ i))
                (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])))
              linarith only [h1]
            herr := fun l hl => by
              simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
              refine (hunred l hl).2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hP_pos.le) (by norm_num))
              refine mul_le_mul_of_nonneg_right ?_ (by linarith only [P.hS1_ge])
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (hchol.hG_le l (by omega)) (by linarith only [P.hGsq_ge]) }
        have hM_fit_i : (1 + (i : ℚ)) * (2 : ℚ) ^ 302 ≤ ((2 : ℚ) ^ 156) ^ 2 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + i ≤ 65) : (1 + (i : ℚ)) ≤ 65) (by positivity)).trans P.hM_156
        have hS1_fit_i : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 254 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 48 / 25) (by omega : i ≤ k)) (by norm_num))
            (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])).trans P.hS1_sr
        obtain ⟨hsr_fit, B_sr, hlat_sr, hdet_sr, _, hoth_sr, hspan_sr, hrow_sr, hred_sr, hgs_sr, hrowSq_sr, h156_sr, hfin255_sr, _⟩ :=
          srLoopFn_sound_tight (B_init := B_init) (psi_init := fun _ => 0) (trackPsi := 0) (p := 0)
            hchol him hm_k hk65 P.hS1_ge P.hGsq_ge hP_unred_G P.hM_nn hgs_le
            (fun a ha => hB156 a (by omega) (by omega)) hS1_fit_i (hB156 i him hik) hM_fit_i
            Bmat (fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, and_self, ↓reduceDIte])
            (fun _ => 0) (fun h => absurd rfl h) sr0
            (fun c hc => by dsimp only [sr0]; simp only [hc, ↓reduceDIte])
            (fun h => absurd rfl h) hsri0
        let G1 : Nat → Nat → Int := fun a b =>
          if ha : a < k then if hb : b < k then gramMat B_sr ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
        refine ⟨G0, MU0, D0, Bmat, sr0, G1,
          fun _ => ⟨hG0_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos, hG0_fit,
            fun j hj l hl => by simpa only [hj, ↓reduceIte] using hT0_fit j hj l hl,
            hP0_fit, hM0_fit,
            fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, and_self, ↓reduceDIte]; exact hB_mem r (by omega) c hc,
            fun c hc => by dsimp only [sr0]; simp only [hc, ↓reduceDIte]; exact (hB_mem i him c hc).symm,
            fun _ _ => rfl, hsr_fit, hfin255_sr⟩,
          fun s_sr hs_i0 hs_i1 => ?_⟩
        have hB_sr_eq : stateToMat sb m B_init s_sr = B_sr := by
          funext r c
          by_cases hi0 : i = 0
          · subst hi0
            have hm_eq := hs_i0 rfl
            have hsr0_eq : ∀ c', (srLoopFn Bmat MU0 (fun _ => 0) 0 0 0 sr0).row c' = sr0.row c' := fun _ => rfl
            dsimp only [stateToMat]; split_ifs with hrm
            · have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_eq]
              rw [h1, hB_mem r.val hrm c.val c.isLt]
              by_cases hr0 : r.val = 0
              · have := hrow_sr c.val c.isLt; rw [hsr0_eq] at this; dsimp only [sr0] at this; rw [dite_eq_left c.isLt] at this
                have hreq : r = ⟨0, hik⟩ := Fin.ext hr0
                change B0 r c = B_sr r c; rw [hreq]; exact this
              · exact (congrFun (hoth_sr r.val r.isLt hr0) c).symm
            · have h0 := congrFun (hoth_sr r.val r.isLt (by omega)) c
              have hb0 : B0 r c = B_init r c := by dsimp only [B0, stateToMat]; rw [ite_eq_right hrm]
              exact hb0.symm.trans h0.symm
          · obtain ⟨hme_sr, hrow_m⟩ := hs_i1 hi0
            dsimp only [stateToMat]; split_ifs with hrm
            · by_cases hri : r.val = i
              · have hreq : r = ⟨i, hik⟩ := Fin.ext hri
                rw [hreq, hrow_m c.val c.isLt, hrow_sr c.val c.isLt]
              · have hmul : r.val * k + c.val < 65 * 65 := by
                  have h1 : (r.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
                  rw [Nat.add_mul, Nat.one_mul] at h1; have := c.isLt; omega
                have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
                  getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                    unfold CholMod SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr
                    unfold Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
                    rintro (h|h)
                    · rcases h with h | h <;> omega
                    · rcases h with h | h | h | h | h | ⟨h0, _⟩
                      · omega
                      · omega
                      · omega
                      · by_cases hlt : r.val < i
                        · have hm1 := Nat.mul_le_mul_right k (show r.val + 1 ≤ i by omega); rw [Nat.add_mul, Nat.one_mul] at hm1; have := c.isLt; omega
                        · have hm1 := Nat.mul_le_mul_right k (show i + 1 ≤ r.val by omega); rw [Nat.add_mul, Nat.one_mul] at hm1; omega
                      · omega
                      · exact absurd rfl h0)
                rw [h1, hB_mem r.val hrm c.val c.isLt]
                exact (congrFun (hoth_sr r.val r.isLt hri) c).symm
            · have h0 := congrFun (hoth_sr r.val r.isLt (by omega)) c
              have hb0 : B0 r c = B_init r c := by dsimp only [B0, stateToMat]; rw [ite_eq_right hrm]
              exact hb0.symm.trans h0.symm
        have hB_sr_s : ∀ a (ha : a < i), B_sr ⟨a, Nat.lt_trans ha hik⟩ = B0 ⟨a, Nat.lt_trans ha hik⟩ :=
          fun a ha => hoth_sr a (Nat.lt_trans ha hik) (Nat.ne_of_lt ha)
        have hchol_sr : FPCholeskyInvTight B_sr MU0 D0 i 384 0 (136 / 100) G :=
          fsl_fpCholeskyInvTight_congr hchol hB_sr_s (by rw [hdet_sr]; exact hchol.hdet) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
        have hrowS_sr : ∀ r (hr : r ≤ i), rowSqS B_sr r (by omega) 0 ≤ S1 ^ 2 := fun r hr => by
          by_cases hri : r = i
          · subst hri; unfold rowSqS; rw [pow_zero, div_one]
            exact hrowSq_sr.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + r ≤ 65)) (by positivity)).trans P.hM_S1)
          · unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
            have heq : ∑ c : Fin k, (B_sr ⟨r, by omega⟩ c : ℚ) ^ 2 = rowSqQ B0 r (by omega) := by
              rw [rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r (by omega) hri) c]
            rw [heq]; have := hrowS r (by omega) (by omega); unfold rowSqS at this; rwa [pow_zero, div_one] at this
        have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
          dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
          rw [stateToMat_gram_eq him (by omega) hm_k, hB_sr_eq]
        have hMU_sr : ∀ a < i, ∀ b < a, getS s_sr (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
          by_cases hi0 : i = 0
          · subst hi0; exact absurd ha (Nat.not_lt_zero _)
          · obtain ⟨hme_sr, _⟩ := hs_i1 hi0
            have ha_tri : a * (a - 1) / 2 + b < 2080 := by
              have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
            exact getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
              unfold CholMod SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr
              unfold OFF_MU OFF_R_ROW OFF_DIVTMP Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW
              rintro (h|h)
              · rcases h with h | h <;> omega
              · rcases h with h | h | h | h | h | ⟨h0, _⟩
                · omega
                · omega
                · omega
                · have : i * k < 65 * 65 := by
                    have h1 : (i + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
                    rw [Nat.add_mul, Nat.one_mul] at h1; omega
                  omega
                · have := fssrt_tri_lt (j := 0) ha hb; omega
                · exact absurd rfl h0)
        have hD_sr : ∀ a < i, getS s_sr (dEntryAddr sb a) 14 = D0 a := fun a ha => by
          by_cases hi0 : i = 0
          · exact absurd (hi0 ▸ ha) (Nat.not_lt_zero _)
          · obtain ⟨hme_sr, _⟩ := hs_i1 hi0
            exact getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
              unfold CholMod SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr
              unfold OFF_D OFF_R_ROW OFF_DIVTMP Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW
              rintro (h|h)
              · rcases h with h | h <;> omega
              · rcases h with h | h | h | h | h | ⟨h0, _⟩
                · omega
                · omega
                · omega
                · have : i * k < 65 * 65 := by
                    have h1 : (i + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
                    rw [Nat.add_mul, Nat.one_mul] at h1; omega
                  omega
                · omega
                · exact absurd rfl h0)
        have hred1 := fp_cholesky_reduced_err_tight hchol_sr hik (by decide : 0 ≤ 384)
          (fun j hj => hred_sr j hj)
          (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
          (fun j hj => by rw [fpCholRShift_eq]; congr 1; exact fssrt_gram_zero B_sr hik (by omega))
          (fun _ _ => rfl)
        have hsm_G : ∀ j (hj : j < i), G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := fun j hj => by
          rw [div_le_div_iff₀ hP_pos (by norm_num)]
          have hmul := mul_le_mul (hchol.hG_le j (by omega))
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k))
            (by positivity) (by linarith only [hchol.hG_ge1 k])
          linarith only [hmul, hchol.hG_big]
        have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
          have htri := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega))
            (gsMuQ B_sr i j hik (by omega))
          rw [sub_add_cancel] at htri
          linarith only [htri, (hred1.1 j hj).2, hsm_G j hj, hred_sr j hj]
        have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
          have h1 := hM1_one j hj
          rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
          have h2 : |fpCholMUShift G1 MU0 D0 i j| ≤ (2 : Int) ^ 384 := by exact_mod_cast h1
          have h3 : (2 : Int) ^ 384 < (2 : Int) ^ 447 := pow_lt_pow_right₀ (by decide) (by decide)
          have := abs_le.mp h2; omega
        obtain ⟨hG1_fit, hT1_fit, hP1_fit, _⟩ :=
          fpChol_all_fit_tight hchol_sr hik hk65 le_rfl (by decide : 0 ≤ 384) P.hS1_ge P.hS1_le hrowS_sr
            (fun l hl => by unfold gsSqS; rw [pow_zero, div_one]; exact (hgs_sr l (by omega) ▸ hgs_le l (by omega)).trans (by dsimp only [S1]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide)))
            G1 (fun j hj => by simp only [Nat.sub_zero]; exact fssrt_gram_zero B_sr hik (by omega))
            (fun j hj => (hred1.1 j hj).1.trans (mul_le_of_le_one_left (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by linarith only [hsm_G j hj])))
            (fun j hj => (hred1.1 j hj).2.trans (by linarith only [hsm_G j hj]))
            (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
        refine ⟨hG1_eq, hMU_sr, hD_sr, hD0_pos, hG1_fit, hT1_fit, hP1_fit, hM1_447, fun s_end hme_end hMU_new hD_new => ?_⟩
        have hB_end_eq : stateToMat sb m B_init s_end = B_sr := by
          rw [← hB_sr_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
          · have hmul : r.val * k + c.val < 65 * 65 := by
              have h1 : (r.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
              rw [Nat.add_mul, Nat.one_mul] at h1; have := c.isLt; omega
            exact getS_congr fun w hw => hme_end.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
              unfold CholMod StoreRowMod bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
              rintro (h|h)
              · rcases h with h | h <;> omega
              · rcases h with h | ⟨j, hj, h⟩ | h
                · omega
                · have htri : i * (i - 1) / 2 + j < 2080 := by
                    have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
                  omega
                · omega)
          · rfl
        have hMU_old : ∀ a < i, ∀ b < a, getS s_end (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
          have ha_tri : a * (a - 1) / 2 + b < 2080 := by
            have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
          exact (getS_congr fun w hw => hme_end.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_MU OFF_R_ROW OFF_D OFF_DIVTMP
            rintro (h|h|⟨j, _, h⟩|h) <;> try omega
            · have := fssrt_tri_lt (j := j) ha hb; omega)).trans (hMU_sr a ha b hb)
        have hD_old : ∀ a < i, getS s_end (dEntryAddr sb a) 14 = D0 a := fun a ha =>
          (getS_congr fun w hw => hme_end.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
            rintro (h|h)
            · rcases h with h | h <;> omega
            · rcases h with h | ⟨j, hj, h⟩ | h
              · omega
              · have htri : i * (i - 1) / 2 + j < 2080 := by
                  have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
                omega
              · have : 112 * a + 8 * w < 112 * i := by
                  have := Nat.mul_le_mul_left 112 (show a + 1 ≤ i by omega); omega
                omega)).trans (hD_sr a ha)
        have hD0_new : i = 0 → (getS s_end (dEntryAddr sb 0) 14 : ℚ) / (2 : ℚ) ^ 384 = gsSqS B_sr 0 (by omega) 0 := fun hi0 => by
          subst hi0; rw [hD_new, fpCholRShift_eq]
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
          dsimp only [G1]; simp only [hik, ↓reduceDIte]
          have hgs0 : gsSqS B_sr 0 hik 0 = (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
            unfold gsSqS; rw [pow_zero, div_one, ← gsR_self B_sr hchol_sr.hdet hik, gsR_eq_cholesky B_sr hik hik]
            simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
          rw [hgs0, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_cancel_right₀ _ hP_pos.ne']
        have hDi_err : |(getS s_end (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0| ≤
            (G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0 := by
          by_cases hi0 : i = 0
          · subst hi0; rw [hD0_new rfl, sub_self, abs_zero]
            exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 0]) (by positivity)) hP_pos.le) (gsSqS_pos B_sr hchol_sr.hdet hik 0).le
          · rw [hD_new]
            have hRi := hred1.2.2 (by omega : 1 ≤ i)
            have hlov_i : gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i := by
              have h := hlov_all (i - 1) (by omega)
              unfold gsSqS at h ⊢; simp only [pow_zero, div_one] at h ⊢
              rw [hgs_sr (i - 1) (by omega), hgs_sr i (by omega)]
              simpa only [show i - 1 + 1 = i by omega] using h
            calc _ ≤ (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) 0 := hRi
              _ = (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * (gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1)) := by ring
              _ ≤ (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i) :=
                  mul_le_mul_of_nonneg_left hlov_i (by positivity)
              _ = (73 / 100 * 136 / 100 : ℚ) * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) := by ring
              _ ≤ 1 * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 i]) (by positivity)) hP_pos.le) (gsSqS_pos B_sr hchol_sr.hdet hik 0).le)
              _ = _ := one_mul _
        have hchol_next : FPCholeskyInvTight B_sr (fun a b => getS s_end (muTriAddr sb a b) 7)
            (fun a => getS s_end (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) G :=
          { hi := by omega, hdet := hchol_sr.hdet, halpha_ge := by norm_num, halpha_le := by norm_num
            hG_ge1 := hchol.hG_ge1, hG_le := hchol.hG_le, hG_big := hchol.hG_big
            hlow0 := fun _ => by
              unfold gsSqS; rw [pow_zero, div_one, hgs_sr 0 (by omega)]
              have := hlow_all 0 (by omega); unfold gsSqS at this; rwa [pow_zero, div_one] at this
            hD0_exact := fun _ => by
              by_cases hi0 : i = 0
              · exact hD0_new hi0
              · rw [hD_old 0 (by omega)]; exact hchol_sr.hD0_exact (by omega)
            hmu := fun a b ha hb => by
              by_cases hai : a < i
              · exact hchol_sr.hmu a b hai hb
              · have heq : a = i := by omega
                exact by subst heq; exact hred_sr b hb
            hlov := fun a ha => by
              unfold gsSqS; simp only [pow_zero, div_one]
              rw [hgs_sr a (by omega), hgs_sr (a + 1) (by omega)]
              have := hlov_all a (by omega); unfold gsSqS at this; simpa only [pow_zero, div_one] using this
            hD_err := fun a ha => by
              by_cases hai : a < i
              · rw [hD_old a hai]; exact hchol_sr.hD_err a hai
              · have heq : a = i := by omega
                exact by subst heq; exact hDi_err
            hMU_err := fun a b ha hb => by
              by_cases hai : a < i
              · rw [hMU_old a hai b hb]; exact hchol_sr.hMU_err a b hai hb
              · have heq : a = i := by omega
                exact by subst heq; rw [hMU_new b hb]; exact (hred1.1 b hb).2
            hMU0_err := fun a ha ha0 => by
              by_cases hai : a < i
              · rw [hMU_old a hai 0 ha0]; exact hchol_sr.hMU0_err a hai ha0
              · have heq : a = i := by omega
                exact by subst heq; rw [hMU_new 0 ha0]; exact hred1.2.1 ha0 }
        dsimp only [SizeRedRngInvTight]; rw [hB_end_eq]
        refine ⟨by omega, by omega, sameRowLat_trans hlat_sr hlat, hdet_sr.trans hdet_eq,
          fun r hr hoth => (hoth_sr r hr (by omega)).trans (hfix r hr (by omega)),
          fun r hr c hc => ?_,
          fun l hl => (hgs_sr l hl).symm ▸ hgs_le l hl,
          fun r hr hrk => by
            by_cases hri : r = i
            · subst hri; exact hrowS_sr r le_rfl
            · unfold rowSqS; rw [pow_zero, div_one, rowSqQ_eq_sum]
              have heq : ∑ c : Fin k, (B_sr ⟨r, hrk⟩ c : ℚ) ^ 2 = rowSqQ B0 r hrk := by
                rw [rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r hrk hri) c]
              rw [heq]; have := hrowS r hr hrk; unfold rowSqS at this; rwa [pow_zero, div_one] at this,
          fun r hr hrk c => by
            by_cases hri : r = i
            · subst hri; exact h156_sr c
            · rw [congrFun (hoth_sr r hrk hri) c]; exact hB156 r hr hrk c,
          fun a ha => by
            unfold gsSqS; rw [pow_zero, div_one, hgs_sr a (by omega)]
            have := hlow_all a ha; unfold gsSqS at this; rwa [pow_zero, div_one] at this,
          fun a ha => by
            unfold gsSqS; simp only [pow_zero, div_one]
            rw [hgs_sr a (by omega), hgs_sr (a + 1) (by omega)]
            have := hlov_all a ha; unfold gsSqS at this; simpa only [pow_zero, div_one] using this,
          fun r hr hri1 => by
            by_cases hri : r < i
            · rw [hoth_sr r hr (Nat.ne_of_lt hri)]; exact hspan r hr hri
            · have heq : r = i := by omega
              subst heq
              obtain ⟨c, hc0, hc⟩ := hspan_sr
              have hd_ex : ∀ j : Fin k, j.val ≤ r →
                  ∃ d : Fin k → Int, (∀ t : Fin k, j.val < t.val → d t = 0) ∧
                    ∀ col : Fin k, B0 j col = ∑ t : Fin k, d t * B_init t col := fun j hj =>
                if hji : j.val < r then hspan j.val j.isLt hji
                else by
                  have hjeq : j.val = r := by omega
                  exact ⟨fun t => if t = j then 1 else 0,
                    fun t ht => ite_eq_right (fun h => by subst h; omega),
                    fun col => by
                      rw [congrFun (hfix j.val j.isLt (Or.inr (by omega))) col, Finset.sum_eq_single j]
                      · simp only [↓reduceIte, one_mul]
                      · intro t _ hne; dsimp only; rw [ite_eq_right hne, zero_mul]
                      · intro h; exact absurd (Finset.mem_univ j) h⟩
              let d : Fin k → Fin k → Int := fun j =>
                if hj : j.val ≤ r then Classical.choose (hd_ex j hj) else fun _ => 0
              refine ⟨fun t => ∑ j : Fin k, c j * d j t,
                fun t ht => Finset.sum_eq_zero fun j _ => ?_, fun col => ?_⟩
              · by_cases hj : j.val ≤ r
                · have hs := (Classical.choose_spec (hd_ex j hj)).1 t (by omega)
                  have hdj : d j t = 0 := by dsimp only [d]; rw [dite_eq_left hj]; exact hs
                  rw [hdj, mul_zero]
                · rw [hc0 j (by omega), zero_mul]
              · rw [hc col]
                calc ∑ j : Fin k, c j * B0 j col
                    = ∑ j : Fin k, c j * ∑ t : Fin k, d j t * B_init t col :=
                      Finset.sum_congr rfl fun j _ => by
                        by_cases hj : j.val ≤ r
                        · have hs := (Classical.choose_spec (hd_ex j hj)).2 col
                          have hdj : d j = Classical.choose (hd_ex j hj) := by dsimp only [d]; rw [dite_eq_left hj]
                          rw [hdj, ← hs]
                        · rw [hc0 j (by omega), zero_mul, zero_mul]
                  _ = ∑ t : Fin k, (∑ j : Fin k, c j * d j t) * B_init t col := by
                        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
                        exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm,
          hchol_next⟩
        have hmul : r * k + c < 65 * 65 := by
          have h1 : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact (getS_congr fun w hw => hme_end.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold CholMod StoreRowMod bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h|h)
          · rcases h with h | h <;> omega
          · rcases h with h | ⟨j, hj, h⟩ | h
            · omega
            · have htri : i * (i - 1) / 2 + j < 2080 := by
                have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
              omega
            · omega)).trans (by
            have := congrFun (congrFun hB_sr_eq ⟨r, by omega⟩) ⟨c, hc⟩
            dsimp only [stateToMat] at this; rw [ite_eq_left hr] at this; exact this) }
  have hInv0_st : ∀ s1, MemExcept s0 s1 (fun a => InRange a (sb + OFF_S0_STK + 256) (sb + OFF_S0_STK + 312)) →
      C.Inv lo s1 := fun s1 hme => by
    have hB : stateToMat sb m B_init s1 = stateToMat sb m B_init s0 := by
      funext r c; dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by
          have h1 : (r.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h1; have := c.isLt; omega
        exact getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
      · rfl
    have hM : ∀ a < lo, ∀ b < a, getS s1 (muTriAddr sb a b) 7 = getS s0 (muTriAddr sb a b) 7 := fun a ha b hb => by
      have htri : a * (a - 1) / 2 + b < 2080 := by
        have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
      exact getS_congr fun w hw => hme.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
        unfold InRange muTriAddr OFF_MU OFF_S0_STK; omega)
    have hD : ∀ a < lo, getS s1 (dEntryAddr sb a) 14 = getS s0 (dEntryAddr sb a) 14 := fun a ha =>
      getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
        unfold InRange dEntryAddr OFF_D OFF_S0_STK; omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hInv0
    dsimp only [C, SizeRedRngInvTight]; rw [hB]
    exact ⟨h1, h2, h3, h4, h5,
      fun r hr c hc => by
        have hmul : r * k + c < 65 * 65 := by
          have h1' : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h1'; omega
        exact (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)).trans (h6 r hr c hc),
      h7, h8, h9, h10, h11, h12,
      fsl_fpCholeskyInvTight_congr h13 (fun _ _ => rfl) h13.hdet hM hD⟩
  exact fpSizeRedRng_spec hslice hL hmy mem hk1 hk65 hlo_hi (by omega) hret C hInv0_st hpc hra hx10 hx11 hx12 hx13

end Submission.Tower
