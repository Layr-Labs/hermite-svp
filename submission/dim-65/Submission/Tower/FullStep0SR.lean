import Submission.Tower.FullStep0Leaf
import Submission.Tower.FullStep0Math

/-!
# Step 0 `SizeRedRng` & General-`lo` `fpLLLRange` Wrappers (`FullStep0SR`)

Zero-duplication reusable contract constructors for `FullStep0Bridge.lean`:
1. `fpCholeskyInvGen_mono_G` / `fpCholeskyInvGen_step0G_of_prefix` — transport `FPCholeskyInvGen`
   when `G` is raised pointwise up to `step0G lo G_hi` (`G_hi ≤ 2^50`).
2. `fpLLLRange_step0_G` — wraps `fpLLLRange_math_spec` with `step0_lllMathParams_G` for ANY
   `lo ≥ 0` and `G_hi ∈ [1, 2^50]` (`19`b headroom in `hP_unred`, `38`b in `hS1_sr`).
3. `SizeRedRngInv` + `sizeRedRngContract_of_params` — builds `SizeRedRngContract sb k lo hi`
   for ANY `lo ≤ hi ≤ m ≤ k ≤ 65` and ANY `G_hi ∈ [1, 2^50]` (reusing `srLoopFn_sound_gen`
   and `fpChol_all_fit`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 1: Generic Helpers
-- =====================================================================

private theorem fssr_gram_zero {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hi : i < k) (hj : j < k) :
    (fun a b => if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0) i j =
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ 384 := by
  simp only [hi, hj, ↓reduceDIte]

private theorem fssr_rat_pow2_to_int_abs {x : Int} {e : Nat}
    (h : |(x : ℚ)| ≤ (2 : ℚ) ^ e) :
    -(2 ^ e : Int) ≤ x ∧ x ≤ (2 ^ e : Int) := by
  have hz : |x| ≤ (2 : Int) ^ e := by exact_mod_cast h
  exact abs_le.mp hz

private theorem fssr_int_pow2_lt {a b : Nat} (hab : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide) hab

private theorem fssr_tri_lt {a b i j : Nat} (ha : a < i) (hb : b < a) :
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

/-- Transport `FPCholeskyInvGen` across any `G'` agreeing with `G` on `[0, i)` and monotone with
`G' k * 8^k * 10000 ≤ 2^P`. -/
theorem fpCholeskyInvGen_mono_G {k i P sh2 : Nat} {alpha : ℚ} {G G' : Nat → ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hinv : FPCholeskyInvGen B MU D i P sh2 alpha G)
    (heq : ∀ t < i, G' t = G t)
    (hle : ∀ t, G t ≤ G' t)
    (hmono : ∀ a b, a ≤ b → G' a ≤ G' b)
    (hbig : G' k * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P) :
    FPCholeskyInvGen B MU D i P sh2 alpha G' :=
  { hi := hinv.hi, hdet := hinv.hdet, halpha_ge := hinv.halpha_ge, halpha_le := hinv.halpha_le
    hG_ge1 := fun t => (hinv.hG_ge1 t).trans (hle t)
    hG_mono := hmono
    hG_big := hbig
    hlow0 := fun hi0 => by rw [heq 0 hi0]; exact hinv.hlow0 hi0
    hmu := hinv.hmu
    hlov := fun a ha => by rw [heq a (by omega), heq (a + 1) ha]; exact hinv.hlov a ha
    hD_err := fun a ha => by rw [heq a ha]; exact hinv.hD_err a ha
    hMU_err := fun a b ha hb => by rw [heq b (by omega)]; exact hinv.hMU_err a b ha hb }

/-- Reset `G` to `step0G lo G_hi` given exact-Siegel on `[0, lo)` (`G_hi ∈ [1, 2^50]`). -/
theorem fpCholeskyInvGen_step0G_of_prefix {k lo : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G_hi : ℚ}
    (hinv : FPCholeskyInvGen B MU D lo 384 0 (136 / 100) (fun _ => 1))
    (hk65 : k ≤ 65) (hG1 : 1 ≤ G_hi) (hGle : G_hi ≤ (2 : ℚ) ^ 50) :
    FPCholeskyInvGen B MU D lo 384 0 (136 / 100) (step0G lo G_hi) := by
  refine fpCholeskyInvGen_mono_G hinv
    (fun t ht => by unfold step0G; rw [ite_eq_left ht])
    (fun t => by unfold step0G; split_ifs <;> linarith only [hG1])
    (fun a b hab => by
      unfold step0G; split_ifs <;> first | exact le_rfl | linarith only [hG1] | omega)
    ?_
  have hGk : step0G lo G_hi k ≤ (2 : ℚ) ^ 50 := by
    unfold step0G; split_ifs
    · exact one_le_pow₀ (by norm_num)
    · exact hGle
  have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 195 := by
    have h1 : (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
    have h2 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by
      rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]
    exact h2 ▸ h1
  have h10k : (10000 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
  calc step0G lo G_hi k * (8 : ℚ) ^ k * 10000
      ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 195 * (2 : ℚ) ^ 14 := by
        refine mul_le_mul ?_ h10k (by norm_num) (by positivity)
        exact mul_le_mul hGk h8 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 259 := by rw [← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)

-- =====================================================================
-- Section 2: General-`lo` Step-0 `fpLLLRange` Wrapper (`G_hi ≤ 2^50`)
-- =====================================================================

/-- Step-0 `fpLLLRange(sb, k, lo, hi, 0, 0)` wrapper for ANY `lo ≥ 0` and `G_hi ∈ [1, 2^50]`,
using `step0_lllMathParams_G` (`M_sq = 65 * 2^66`, `S1 = 2^60`, `G_sqrt = 2^25`). -/
theorem fpLLLRange_step0_G {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq G_hi : ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hG_le : G_hi ≤ (2 : ℚ) ^ 50)
    (hL_min : 0 < lo → (hlohi : lo < hi) →
      ∀ B : Fin k → Fin k → Int, SameRowLat B B_init →
        (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) →
        L_lo_sq ≤ gsSqQ B lo (by omega))
    (hL_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_init (lo - 1) (by omega) ≤ (136 / 100 : ℚ) * L_lo_sq * G_hi)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvGen B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 0 (136 / 100) (step0G lo G_hi))
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66)
    (hrow0 : ∀ r (_hr : r < hi) (hrk : r < k), rowSqS B_init r hrk 0 ≤ ((2 : ℚ) ^ 65) ^ 2)
    (hB190_0 : ∀ r (_hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = 0#64)
    (hx15 : s0.getReg .x15 = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      LLLMathInv sb m lo hi 0 0 0 B_init (fun _ => 0)
        ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 65) (step0G lo G_hi) hi sf := by
  have P := step0_lllMathParams_G hk1 hk65 hlo_hi hhi_m hm_k hG_le hL_min hL_gap
  obtain ⟨sf, r, hpc', hm', hcs', hout⟩ :=
    fpLLLRange_math_spec (psi_init := fun _ => 0) hslice hL hmy mem P hB0_eq hchol0 hgs0 hrow0 hB190_0
      (fun h => absurd rfl h) hpot0 hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  rcases hout with ⟨hx10', hInv⟩ | ⟨_, hne, _⟩
  · exact ⟨sf, r, hpc', hm', hcs', hx10', hInv⟩
  · exact absurd rfl hne

-- =====================================================================
-- Section 3: Reusable `SizeRedRngContract` (`sh2 = 0`, `G_hi ≤ 2^50`)
-- =====================================================================

/-- Invariant for `fpSizeRedRng(sb, k, lo, hi)` on `m` rows (`sh2 = 0, G = step0G lo G_hi`).
Preserves `SameRowLat`, `det`, rows `< lo` and `≥ hi`, `gsSqQ`, `rowSqS`, `|B| ≤ 2^190`,
and `FPCholeskyInvGen` at index `i`. -/
def SizeRedRngInv (sb k m lo hi : Nat) (hhi : hi ≤ m) (hmk : m ≤ k) (B_init : Fin k → Fin k → Int)
    (G : Nat → ℚ) (i : Nat) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  lo ≤ i ∧ i ≤ hi ∧
  SameRowLat B B_init ∧
  (Matrix.of B).det = (Matrix.of B_init).det ∧
  (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
  (∀ r (hr : r < m) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, Nat.lt_of_lt_of_le hr hmk⟩ ⟨c, hc⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66) ∧
  (∀ r (_hr : r < m) (hrk : r < k), rowSqS B r hrk 0 ≤ ((2 : ℚ) ^ 65) ^ 2) ∧
  (∀ r (_hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190) ∧
  (∀ a (ha : a < hi), (1 : ℚ) ≤ G a * gsSqS B a (by omega) 0) ∧
  (∀ a (ha : a + 1 < hi), gsSqS B a (by omega) 0 * G a ≤
    (136 / 100 : ℚ) * gsSqS B (a + 1) (by omega) 0 * G (a + 1)) ∧
  FPCholeskyInvGen B (fun a b => getS s (muTriAddr sb a b) 7)
    (fun a => getS s (dEntryAddr sb a) 14) i 384 0 (136 / 100) G

/-- Construct `SizeRedRngContract sb k lo hi` for ANY `LLLMathParams` (`sh2 = 0`, `M_sq = 65 * 2^66`, `S1 = 2^60`). -/
noncomputable def sizeRedRngContract_of_params {regions : MemoryRegions} {image : Image}
    {sb k m lo hi : Nat} {B_init : Fin k → Fin k → Int} {L_lo_sq G_hi : ℚ}
    (mem : Step0Mem regions image sb)
    (P : LLLMathParams m lo hi 0 0 0 B_init ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 65) ((2 : ℚ) ^ 25) L_lo_sq (step0G lo G_hi)) :
    SizeRedRngContract sb k lo hi where
  Inv := SizeRedRngInv sb k m lo hi P.hhi_m P.hm_k B_init (step0G lo G_hi)
  inv_mem := fun i s1 s2 hmem hI => by
    dsimp only [SizeRedRngInv] at hI ⊢
    have hB : stateToMat sb m B_init s2 = stateToMat sb m B_init s1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hMU : (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 := by
      funext a b; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 := by
      funext a; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    rw [hB, hMU, hD]
    exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1,
      fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (hI.2.2.2.2.2.1 r hr c hc),
      hI.2.2.2.2.2.2⟩
  step_row := fun i s hloi hihi hI => by
    set G := step0G lo G_hi
    set M_sq : ℚ := (65 : ℚ) * (2 : ℚ) ^ 66
    set S1 : ℚ := (2 : ℚ) ^ 65
    set G_sqrt : ℚ := (2 : ℚ) ^ 25
    have hsb := mem.hsb_lt
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    have him : i < m := Nat.lt_of_lt_of_le hihi P.hhi_m
    have hik : i < k := Nat.lt_of_lt_of_le him P.hm_k
    have hk65 := P.hk65
    set B0 := stateToMat sb m B_init s
    set MU0 : Nat → Nat → Int := fun a b => getS s (muTriAddr sb a b) 7
    set D0 : Nat → Int := fun a => getS s (dEntryAddr sb a) 14
    obtain ⟨_, _, hlat, hdet_eq, hfix, hB_mem, hgs_le, hrowS, hB190, hlow_all, hlov_all, hchol⟩ := hI
    have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
      have herr := hchol.hD_err j hj
      have hgs_p := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
      have hsm : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ hP_pos (by norm_num)]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by linarith only [hchol.hG_ge1 k])
        linarith only [hmul, hchol.hG_big]
      have hlo : (9999 / 10000 : ℚ) * gsSqS B0 j (by omega) 0 ≤ (D0 j : ℚ) / (2 : ℚ) ^ 384 := by
        have hab := (abs_le.mp herr).1
        have := mul_le_mul_of_nonneg_right hsm hgs_p.le
        linarith only [hab, this]
      have hposQ : (0 : ℚ) < (D0 j : ℚ) :=
        (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
      exact_mod_cast hposQ
    set G0 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B0 ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    have hG0_gram : ∀ j (hj : j < i), G0 i j = gramMat B0 ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - 0) :=
      fun j hj => by simp only [Nat.sub_zero]; exact fssr_gram_zero B0 hik (by omega)
    have hG0_eq : ∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 :=
      fun j hj => by
        dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]
        rw [stateToMat_gram_eq him (by omega) P.hm_k]
    have hunred := fp_cholesky_unreduced_err_gen hchol hik P.hsh2 P.hS1_ge P.hGsq_ge
      (by exact P.hGsq_sq) (hrowS i him hik)
      (fpCholRShift G0 MU0 D0 i) (fpCholMUShift G0 MU0 D0 i)
      (fun j hj => by
        have h := fpCholRShift_eq G0 MU0 D0 i j
        rw [h, hG0_gram j hj]; simp only [Nat.sub_zero, hj, ↓reduceIte, FP_P]; rfl) (fun _ _ => rfl)
    have hR0_bnd : ∀ j (hj : j < i), |(fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := fun j hj => by
      have herr := (hunred j hj).1
      have hgs_j_le : gsSqS B0 j (by omega) 0 ≤ S1 ^ 2 := by
        unfold gsSqS
        have h1 : gsSqQ B0 j (by omega) ≤ 65 * M_sq := by linarith only [hgs_le j (by omega), P.hM_nn]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1
      have hgsR_le : |gsRS B0 i j hik (by omega) 0| ≤ S1 ^ 2 := by
        have hr := fp_gen_gsRS_abs_le hchol hik hj (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
          ((hchol.hG_mono j k (by omega)).trans P.hGsq_sq) (hrowS i him hik)
        have h1 : S1 * G_sqrt * (6 / 5 : ℚ) ^ j ≤ S1 * G_sqrt * (48 / 25 : ℚ) ^ k :=
          mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
            (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge]))
        have hgs_l := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
        have hbound : S1 * G_sqrt * (6 / 5 : ℚ) ^ j ≤ (2 : ℚ) ^ 190 := by
          have hnn : 0 ≤ (48 / 25 : ℚ) ^ k * G_sqrt * S1 :=
            mul_nonneg (mul_nonneg (by positivity) (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])
          linarith only [h1, hnn, P.hS1_sr]
        -- Direct bound via `rowSqS` Cauchy-Schwarz: `|gsRS i j| ≤ S1^2`
        have hcs : (gsRS B0 i j hik (by omega) 0) ^ 2 ≤ S1 ^ 2 * gsSqS B0 j (by omega) 0 := by
          unfold gsRS gsSqS gsSqQ
          have hrow_i := hrowS i him hik
          unfold rowSqS at hrow_i
          have hdot := gsDot_cauchy_schwarz (fun c => (B0 ⟨i, hik⟩ c : ℚ)) (bStar B0 j (by omega))
          have hgram : gsDot (fun c => (B0 ⟨i, hik⟩ c : ℚ)) (fun c => (B0 ⟨i, hik⟩ c : ℚ)) = rowSqQ B0 i hik := by
            rw [rowSqQ_eq_sum]; unfold gsDot; refine Finset.sum_congr rfl fun c _ => by ring
          have hgsr_eq : gsR B0 i j hik (by omega) = gsDot (fun c => (B0 ⟨i, hik⟩ c : ℚ)) (bStar B0 j (by omega)) := rfl
          have hpow1 : ((2 : ℚ) ^ 0) = 1 := pow_zero 2
          rw [hpow1, div_one] at hrow_i ⊢
          rw [div_one, hgsr_eq]; rw [hgram] at hdot
          exact hdot.trans (mul_le_mul_of_nonneg_right hrow_i (Finset.sum_nonneg fun c _ => mul_self_nonneg (bStar B0 j (by omega) c)))
        nlinarith only [hcs, hgs_j_le, sq_abs (gsRS B0 i j hik (by omega) 0), sq_nonneg S1]
      have hsm : G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]
        have h1 : G j * G_sqrt * (10 : ℚ) ^ j * S1 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith only [P.hS1_ge])
          refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge]))
          exact mul_le_mul_of_nonneg_right (hchol.hG_mono j k (by omega)) (by linarith only [P.hGsq_ge])
        have hnn : 0 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge])) (by positivity)) (by linarith only [P.hS1_ge])
        have hPu : G k * G_sqrt * (10 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384 := by
          have h7 : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ 384 := by
            have heq : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) = 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 := by ring
            rw [heq]; exact P.hP_unred
          exact (le_mul_of_one_le_left hnn (by norm_num : (1 : ℚ) ≤ 7000)).trans h7
        exact h1.trans hPu
      have htri := abs_add_le ((fpCholRShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B0 i j hik (by omega) 0)
        (gsRS B0 i j hik (by omega) 0)
      rw [sub_add_cancel] at htri
      have hmul2 := mul_le_mul hsm hgs_j_le (gsSqS_pos B0 hchol.hdet (by omega) 0).le (by norm_num)
      linarith only [htri, herr, hmul2, hgsR_le]
    have hM0_bnd : ∀ j (hj : j < i), |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 240 := fun j hj => by
      have herr := (hunred j hj).2
      have hmu_le : |gsMuQ B0 i j hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ j := by
        have hgs_j := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
        have hr := fp_gen_gsRS_abs_le hchol hik hj (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
          ((hchol.hG_mono j k (by omega)).trans P.hGsq_sq) (hrowS i him hik)
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hj 0, abs_mul, abs_of_pos hgs_j] at hr
        exact le_of_mul_le_mul_right hr hgs_j
      have h65 : (6 / 5 : ℚ) ^ j ≤ (48 / 25 : ℚ) ^ k :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h190 : S1 * G_sqrt * (6 / 5 : ℚ) ^ j ≤ (2 : ℚ) ^ 190 := by
        have hSG_nn : 0 ≤ S1 * G_sqrt := mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
        have h1 := mul_le_mul_of_nonneg_left h65 hSG_nn
        have hnn : (0 : ℚ) ≤ (48 / 25 : ℚ) ^ k * G_sqrt * S1 :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])
        linarith only [h1, hnn, P.hS1_sr]
      have hsm : 4 * (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]
        have h1 : G j * G_sqrt * (10 : ℚ) ^ j * S1 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith only [P.hS1_ge])
          refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge]))
          exact mul_le_mul_of_nonneg_right (hchol.hG_mono j k (by omega)) (by linarith only [P.hGsq_ge])
        have hnn : 0 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge])) (by positivity)) (by linarith only [P.hS1_ge])
        have hPu : 4 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ 384 := by
          have h7 : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) ≤ (2 : ℚ) ^ 384 := by
            have heq : 7000 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) = 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 := by ring
            rw [heq]; exact P.hP_unred
          exact (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℚ) ≤ 7000) hnn).trans h7
        calc 4 * (G j * G_sqrt * (10 : ℚ) ^ j * S1)
            ≤ 4 * (G k * G_sqrt * (10 : ℚ) ^ k * S1) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ (2 : ℚ) ^ 384 := hPu
          _ = 1 * (2 : ℚ) ^ 384 := (one_mul _).symm
      have htri := abs_add_le ((fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega))
        (gsMuQ B0 i j hik (by omega))
      rw [sub_add_cancel] at htri
      have h240 : (2 : ℚ) ^ 190 + 1 ≤ (2 : ℚ) ^ 240 := by
        have h1 : (2 : ℚ) ^ 190 ≤ (2 : ℚ) ^ 239 := pow_le_pow_right₀ (by norm_num) (by decide)
        have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 239 := one_le_pow₀ (by norm_num)
        have h3 : (2 : ℚ) ^ 240 = (2 : ℚ) ^ 239 + (2 : ℚ) ^ 239 := by rw [pow_succ]; ring
        linarith only [h1, h2, h3]
      linarith only [htri, herr, hsm, hmu_le, h190, h240]
    obtain ⟨hG0_fit, hT0_fit, hP0_fit, hM0_fit⟩ :=
      fpChol_all_fit hchol hik P.hk65 (by decide : 0 ≤ 1) P.hsh2 P.hS1_ge P.hS1_le P.hGsq_ge P.hGsq_le
        (fun r hr => hrowS r (by omega) (by omega)) G0 (by simpa only [Nat.add_zero] using hG0_gram) hR0_bnd hM0_bnd
    let Bmat : Nat → Nat → Int := fun r c => if hr : r < k then if hc : c < k then B0 ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0
    let sr0 : SRState := { row := fun c => Bmat i c, muRow := fun l => fpCholMUShift G0 MU0 D0 i l, psiI := 0 }
    have hsr0_inv : FPSizeRedInvGen B0 B0 MU0 sr0.muRow i i 384 hik S1 (G k) G_sqrt := by
      refine ⟨le_rfl, sameRowLat_refl B0, rfl, fun _ _ => rfl, fun t ht1 ht2 => by omega, ?_, ?_⟩
      · intro l hl
        have hgs_l := gsSqS_pos B0 hchol.hdet (by omega : l < k) 0
        have hr := fp_gen_gsRS_abs_le hchol hik hl (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
          ((hchol.hG_mono l k (by omega)).trans P.hGsq_sq) (hrowS i him hik)
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hl 0, abs_mul, abs_of_pos hgs_l] at hr
        have hmu_le : |gsMuQ B0 i l hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l := le_of_mul_le_mul_right hr hgs_l
        have hpow : (6 / 5 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hle2 : S1 * G_sqrt * (6 / 5 : ℚ) ^ l ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ i :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge]))
        exact add_le_add (hmu_le.trans hle2) le_rfl
      · intro l hl
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        have h1 := (hunred l hl).2
        have hGl : G l ≤ G k := hchol.hG_mono l k (by omega)
        have hnum : G l * G_sqrt * (10 : ℚ) ^ l * S1 ≤ G k * G_sqrt * (10 : ℚ) ^ l * S1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGl (by linarith only [P.hGsq_ge])) (by positivity))
            (by linarith only [P.hS1_ge])
        exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hP_pos.le) (by norm_num))
    have hM_fit_i : (1 + (i : ℚ)) * M_sq ≤ ((2 : ℚ) ^ 190) ^ 2 := by
      have hi65 : (1 + (i : ℚ)) ≤ 65 := by exact_mod_cast (by omega : 1 + i ≤ 65)
      exact (mul_le_mul_of_nonneg_right hi65 P.hM_nn).trans P.hM_190
    have hS1_fit_i : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 190 := by
      have hpow : (48 / 25 : ℚ) ^ i ≤ (48 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : 3 * (48 / 25 : ℚ) ^ i ≤ 3 * (48 / 25 : ℚ) ^ k := mul_le_mul_of_nonneg_left hpow (by norm_num)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])).trans P.hS1_sr
    obtain ⟨hsr_fit, B_sr, hlat_sr, hdet_sr, _, hoth_sr, hrow_sr, hred_sr, hgs_sr, hrowSq_sr, h190_sr, hfin255_sr, _⟩ :=
      srLoopFn_sound_gen (B_init := B0) hchol him P.hm_k P.hk65 P.hS1_ge P.hGsq_ge P.hP_unred P.hM_nn hgs_le
        (fun a ha => hB190 a (by omega) (by omega)) hS1_fit_i (hB190 i him hik) hM_fit_i
        Bmat (fun r hr c hc => by
          dsimp only [Bmat]; rw [dite_eq_left (by omega : r < k), dite_eq_left hc])
        (fun _ => 0) (fun _ => 0) (fun h => False.elim (h rfl)) sr0
        (fun c hc => by
          dsimp only [sr0, Bmat]; rw [dite_eq_left hik, dite_eq_left hc])
        (fun h => False.elim (h rfl)) hsr0_inv
    set G1 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B_sr ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    refine ⟨G0, MU0, D0, Bmat, sr0, G1, ?_, ?_⟩
    · exact fun _ => ⟨hG0_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
        by simpa only [Nat.add_zero] using hG0_fit,
        fun j hj l hl => by have h := hT0_fit j (by omega) l hl; simp only [hj, ↓reduceIte] at h; exact h,
        by simpa only [Nat.add_zero] using hP0_fit, hM0_fit,
        fun r hr c hc => by
          rw [hB_mem r (by omega) c hc]; dsimp only [Bmat]
          rw [dite_eq_left (Nat.lt_of_le_of_lt hr hik), dite_eq_left hc],
        fun c hc => by
          rw [hB_mem i him c hc]; dsimp only [sr0, Bmat]
          rw [dite_eq_left hik, dite_eq_left hc],
        fun _ _ => rfl, hsr_fit, hfin255_sr⟩
    intro s_sr hs_i0 hs_i1
    have hB1_eq : stateToMat sb m B_init s_sr = B_sr := by
      funext r c
      by_cases hi0 : i = 0
      · subst hi0
        have hmem_eq : stateToMat sb m B_init s_sr = B0 := by
          funext r' c'; dsimp only [B0, stateToMat]; split_ifs
          · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hs_i0 rfl]
          · rfl
        rw [hmem_eq]
        by_cases hr0 : r.val = 0
        · have := hrow_sr c.val c.isLt
          dsimp only [srLoopFn, sr0, Bmat] at this
          rw [dite_eq_left hik, dite_eq_left c.isLt] at this
          rw [show r = ⟨0, hik⟩ from Fin.ext hr0]; exact this
        · exact (congrFun (hoth_sr r.val r.isLt hr0) c).symm
      · obtain ⟨hme_sr, hrow_m⟩ := hs_i1 (by omega)
        by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases hri : r.val = i
          · rw [show r = ⟨i, hik⟩ from Fin.ext hri]; exact (hrow_m c.val c.isLt).trans (hrow_sr c.val c.isLt)
          · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
            have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
                have hik_le : i * k + k ≤ 65 * 65 := by
                  have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
                  rw [Nat.add_mul, Nat.one_mul] at h; exact h
                unfold CholMod SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_R_ROW OFF_MU Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
                simp only [ne_eq, not_true_eq_false, false_and, or_false]
                have hrow_ne : ¬(sb + 4096 + 32 * (i * k + 0) ≤ sb + 4096 + 32 * (r.val * k + c.val) + 8 * w ∧
                    sb + 4096 + 32 * (r.val * k + c.val) + 8 * w < sb + 4096 + 32 * (i * k + 0) + 32 * k) := by
                  rintro ⟨h1, h2⟩
                  by_cases hlt : r.val < i
                  · have hmul1 : (r.val + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hmul1; have hc := c.isLt; omega
                  · have hmul1 : (i + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hmul1; omega
                omega)
            rw [h1, hB_mem r.val hrm c.val c.isLt]
            exact (congrFun (hoth_sr r.val r.isLt hri) c).symm
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          exact (congrFun (hoth_sr r.val r.isLt (by omega)) c).symm |> fun h => by
            dsimp only [B0, stateToMat] at h; simp only [hrm, ↓reduceIte] at h; exact h
    have hMU_sr_old : ∀ a < i, ∀ b < a, getS s_sr (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
      by_cases hi0 : i = 0
      · omega
      · obtain ⟨hme_sr, _⟩ := hs_i1 hi0
        have ha_tri : a * (a - 1) / 2 + b < 2080 := by
          have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        have hik_le : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        exact getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
          unfold CholMod SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_R_ROW Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
          simp only [ne_eq, not_true_eq_false, false_and, or_false]; omega)
    have hD_sr_old : ∀ a < i, getS s_sr (dEntryAddr sb a) 14 = D0 a := fun a ha => by
      by_cases hi0 : i = 0
      · omega
      · obtain ⟨hme_sr, _⟩ := hs_i1 hi0
        have hik_le : i * k + k ≤ 65 * 65 := by
          have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h; exact h
        exact getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
          unfold CholMod SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_MU OFF_R_ROW Step0.OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP
          simp only [ne_eq, not_true_eq_false, false_and, or_false]; omega)
    have hdet_sr' : (Matrix.of B_sr).det ≠ 0 := by rw [hdet_sr]; exact hchol.hdet
    have hchol_sr : FPCholeskyInvGen B_sr MU0 D0 i 384 0 (136 / 100) G :=
      fsl_fpCholeskyInvGen_congr hchol (fun r hr => hoth_sr r (by omega) (by omega)) hdet_sr'
        (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    have hrowS_sr : ∀ r (hr : r ≤ i), rowSqS B_sr r (by omega) 0 ≤ S1 ^ 2 := fun r hr => by
      by_cases hri : r = i
      · subst hri; unfold rowSqS
        have h65 : (1 + (r : ℚ)) * M_sq ≤ 65 * M_sq :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + r ≤ 65)) P.hM_nn
        exact (div_le_div_of_nonneg_right (hrowSq_sr.trans h65) (by positivity)).trans P.hM_S1
      · have hrow_eq : rowSqQ B_sr r (by omega) = rowSqQ B0 r (by omega) := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          refine Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r (by omega) hri) c]
        unfold rowSqS; rw [hrow_eq]; exact hrowS r (by omega) (by omega)
    have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 :=
      fun j hj => by
        dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
        rw [stateToMat_gram_eq him (by omega) P.hm_k, hB1_eq]
    have hG1_gram : ∀ j (hj : j < i + 1), G1 i j = gramMat B_sr ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - 0) :=
      fun j hj => by simp only [Nat.sub_zero]; exact fssr_gram_zero B_sr hik (by omega)
    have hred1 := fp_cholesky_reduced_err_gen hchol_sr hik P.hsh2 hred_sr
      (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
      (fun j hj => by rw [fpCholRShift_eq, hG1_gram j (by omega)]; rfl)
      (fun _ _ => rfl)
    have hR1_bnd : ∀ j (hj : j < i), |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := fun j hj => by
      have herr := (hred1.1 j hj).1
      have hgs_j : gsSqS B_sr j (by omega) 0 ≤ S1 ^ 2 := by
        unfold gsSqS
        have h1 : gsSqQ B_sr j (by omega) ≤ 65 * M_sq := by
          rw [hgs_sr j (by omega)]; linarith only [hgs_le j (by omega), P.hM_nn]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1
      have hr_le : |gsRS B_sr i j hik (by omega) 0| ≤ S1 ^ 2 := by
        rw [gsRS_eq_mu_mul_gsSqS B_sr hdet_sr' hik (by omega) hj 0, abs_mul,
            abs_of_pos (gsSqS_pos B_sr hdet_sr' (by omega) 0)]
        calc _ ≤ (501 / 1000 : ℚ) * S1 ^ 2 := mul_le_mul (hred_sr j hj) hgs_j (gsSqS_pos B_sr hdet_sr' (by omega) 0).le (by norm_num)
          _ ≤ S1 ^ 2 := by linarith only [sq_nonneg S1]
      have hsm : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol_sr.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by linarith only [hchol_sr.hG_ge1 k])
        have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith only [hchol_sr.hG_ge1 k]) (by positivity)
        have hbig := hchol_sr.hG_big
        calc G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k := hmul
          _ ≤ G k * (8 : ℚ) ^ k * 10000 := by linarith only [hnn]
          _ ≤ (2 : ℚ) ^ 384 := hbig
      have htri := abs_add_le ((fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B_sr i j hik (by omega) 0)
        (gsRS B_sr i j hik (by omega) 0)
      rw [sub_add_cancel] at htri
      have hmul2 := mul_le_mul hsm hgs_j (gsSqS_pos B_sr hdet_sr' (by omega) 0).le (by norm_num)
      linarith only [htri, herr, hmul2, hr_le]
    have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
      have herr := (hred1.1 j hj).2
      have hsm : 4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol_sr.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by linarith only [hchol_sr.hG_ge1 k])
        have hnn : 0 ≤ G j * (8 : ℚ) ^ j := mul_nonneg (by linarith only [hchol_sr.hG_ge1 j]) (by positivity)
        calc 4 * (G j * (8 : ℚ) ^ j)
            ≤ 10 * (G k * (8 : ℚ) ^ k) := mul_le_mul (by norm_num) hmul hnn (by norm_num)
          _ = (1 / 1000 : ℚ) * (G k * (8 : ℚ) ^ k * 10000) := by ring
          _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left hchol_sr.hG_big (by norm_num)
      have htri := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega))
        (gsMuQ B_sr i j hik (by omega))
      rw [sub_add_cancel] at htri
      linarith only [htri, herr, hsm, hred_sr j hj]
    have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
      have h1 := hM1_one j hj
      rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
      have h2 := fssr_rat_pow2_to_int_abs h1
      have h384 := fssr_int_pow2_lt (a := 384) (b := 447) (by decide)
      exact ⟨(neg_lt_neg h384).le.trans h2.1, lt_of_le_of_lt h2.2 h384⟩
    obtain ⟨hG1_fit, hT1_fit, hP1_fit, _⟩ :=
      fpChol_all_fit hchol_sr hik P.hk65 le_rfl P.hsh2 P.hS1_ge P.hS1_le P.hGsq_ge P.hGsq_le
        hrowS_sr G1 hG1_gram hR1_bnd (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
    refine ⟨hG1_eq, hMU_sr_old, hD_sr_old, hD0_pos, hG1_fit, hT1_fit, hP1_fit, hM1_447, ?_⟩
    intro s_end hme_end hMU_new hD_new
    have hB_end : stateToMat sb m B_init s_end = B_sr := by
      rw [← hB1_eq]; funext r c
      dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
        exact getS_congr fun w hw => hme_end.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold CholMod StoreRowMod bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)
      · rfl
    have hMU_end_old : ∀ a < i, ∀ b < a, getS s_end (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
      have ha_tri : a * (a - 1) / 2 + b < 2080 := by
        have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
      exact (getS_congr fun w hw => hme_end.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
        unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_MU OFF_R_ROW OFF_D OFF_DIVTMP
        rintro (h | h | ⟨j, hj, h⟩ | h) <;> try omega
        · have := fssr_tri_lt (j := j) ha hb; omega)).trans (hMU_sr_old a ha b hb)
    have hD_end_old : ∀ a < i, getS s_end (dEntryAddr sb a) 14 = D0 a := fun a ha =>
      (getS_congr fun w hw => hme_end.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
        unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP
        rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)).trans (hD_sr_old a ha)
    have hsq_sr_eq : ∀ a (ha : a < k), gsSqS B_sr a ha 0 = gsSqS B0 a ha 0 := fun a ha => by
      unfold gsSqS; rw [hgs_sr a ha]
    have hDi_err : |(getS s_end (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0| ≤
        (G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0 := by
      rw [hD_new]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 := fpCholRShift_eq G1 MU0 D0 0 0
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
        rw [h0]; change |(((if ha : 0 < k then if hb : 0 < k then gramMat B_sr ⟨0, ha⟩ ⟨0, hb⟩ * (2 : Int) ^ 384 else 0 else 0) : Int) : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr 0 hik 0| ≤ _
        rw [dite_eq_left hik, dite_eq_left hik]
        have hgs0 : gsSqS B_sr 0 hik 0 = (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
          unfold gsSqS; rw [pow_zero, div_one]
          have := gsR_self B_sr hdet_sr' hik
          have hch := gsR_eq_cholesky B_sr hik hik
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [← this, hch]
        rw [hgs0]
        have hrew : ((gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ * (2 : Int) ^ 384 : Int) : ℚ) / (2 : ℚ) ^ 384 =
            (gramMat B_sr ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by push_cast; field_simp
        rw [hrew, sub_self, abs_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol_sr.hG_ge1 0]) (by positivity)) (by positivity))
          (hgs0 ▸ (gsSqS_pos B_sr hdet_sr' hik 0).le)
      · have hlov_i : gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1) ≤
            (136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i := by
          rw [hsq_sr_eq (i - 1) (by omega), hsq_sr_eq i hik]
          simpa only [show i - 1 + 1 = i by omega] using hlov_all (i - 1) (by omega)
        calc |(fpCholRShift G1 MU0 D0 i i : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0|
            ≤ (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) 0 := hred1.2 (by omega)
          _ = (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ 384) * (gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1)) := by ring
          _ ≤ (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i) :=
              mul_le_mul_of_nonneg_left hlov_i (by positivity)
          _ = ((71 / 100 : ℚ) * (136 / 100 : ℚ)) * ((G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) := by ring
          _ ≤ 1 * ((G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) :=
              mul_le_mul_of_nonneg_right (by norm_num)
                (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol_sr.hG_ge1 i]) (by positivity)) (by positivity))
                  (gsSqS_pos B_sr hdet_sr' hik 0).le)
          _ = _ := one_mul _
    have hchol_next : FPCholeskyInvGen B_sr (fun a b => getS s_end (muTriAddr sb a b) 7)
        (fun a => getS s_end (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) G :=
      ⟨by omega, hdet_sr', hchol_sr.halpha_ge, hchol_sr.halpha_le, hchol_sr.hG_ge1, hchol_sr.hG_mono, hchol_sr.hG_big,
        fun _ => by rw [hsq_sr_eq 0 (by omega)]; exact hlow_all 0 (by omega),
        fun a b ha hb => if hai : a < i then hchol_sr.hmu a b hai hb else by
          have hae : a = i := by omega
          subst hae; exact hred_sr b hb,
        fun a ha => by
          rw [hsq_sr_eq a (by omega), hsq_sr_eq (a + 1) (by omega)]
          exact hlov_all a (by omega),
        fun a ha => if hai : a < i then by rw [hD_end_old a hai]; exact hchol_sr.hD_err a hai else by
          have hae : a = i := by omega
          subst hae; exact hDi_err,
        fun a b ha hb => if hai : a < i then by rw [hMU_end_old a hai b hb]; exact hchol_sr.hMU_err a b hai hb else by
          have hae : a = i := by omega
          subst hae; rw [hMU_new b hb]; exact (hred1.1 b hb).2⟩
    refine ⟨by omega, hihi, ?_⟩
    rw [hB_end]
    refine ⟨sameRowLat_trans hlat_sr hlat, hdet_sr.trans hdet_eq,
      fun r hr hdisj => by rw [hoth_sr r hr (by omega)]; exact hfix r hr hdisj,
      fun r hr c hc => by
        have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r ≤ 64 by have := P.hm_k; omega) hk65; omega
        have heq : getS s_end (bEntryAddr sb k r c) 4 = getS s_sr (bEntryAddr sb k r c) 4 :=
          getS_congr fun w hw => hme_end.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
            unfold CholMod StoreRowMod bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
            rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)
        rw [heq]
        have := congrFun (congrFun hB1_eq ⟨r, Nat.lt_of_lt_of_le hr P.hm_k⟩) ⟨c, hc⟩
        dsimp only [stateToMat] at this; rw [ite_eq_left hr] at this; exact this,
      fun l hl => by rw [hgs_sr l hl]; exact hgs_le l hl,
      fun r hr hrk => by
        by_cases hri : r = i
        · subst hri; unfold rowSqS
          have h65 : (1 + (r : ℚ)) * M_sq ≤ 65 * M_sq :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 + r ≤ 65)) P.hM_nn
          exact (div_le_div_of_nonneg_right (hrowSq_sr.trans h65) (by positivity)).trans P.hM_S1
        · have hrow_eq : rowSqQ B_sr r hrk = rowSqQ B0 r hrk := by
            rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
            refine Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r hrk hri) c]
          unfold rowSqS; rw [hrow_eq]; exact hrowS r hr hrk,
      fun r hr hrk c => by
        by_cases hri : r = i
        · subst hri; exact h190_sr c
        · rw [congrFun (hoth_sr r hrk hri) c]; exact hB190 r hr hrk c,
      fun a ha => by rw [hsq_sr_eq a (by have := P.hhi_m; have := P.hm_k; omega)]; exact hlow_all a ha,
      fun a ha => by
        rw [hsq_sr_eq a (by have := P.hhi_m; have := P.hm_k; omega),
            hsq_sr_eq (a + 1) (by have := P.hhi_m; have := P.hm_k; omega)]
        exact hlov_all a ha,
      hchol_next⟩

end Submission.Tower
