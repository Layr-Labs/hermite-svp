import Submission.Tower.FullStep0S8DualSub

/-!
# Complete Verified `fpS8Dual28Code` (`2 ≤ q ≤ 28`, `FullStep0S8Dual`)

Exports **`step0_s8Dual28_spec`**: wide-gap verified specification of `fpS8Dual28Code` covering
BOTH fast path (`2 ≤ q ≤ 16`) AND Core-10 Prefix-Freezing (`17 ≤ q ≤ 28`, `eLast0 ≤ 107`,
`G k ≤ 2^40`, `L_lo_sq ≥ 2^{-45}`), parameterized over `(H, hex_short)` for Cohn–Elkies `q = 28`
and Blichfeldt `2 ≤ q ≤ 28`, and exporting `DMUPrefixEq sb a s0 sf`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

/-- **Complete Verified Specification of `fpS8Dual28Code` (`2 ≤ q ≤ 28`):**
Handles BOTH `2 ≤ q ≤ 16` (fast path, `cy = 10^18 + CY_U16_DUAL + 50`) AND `17 ≤ q ≤ 28`
(Core-10 Prefix-Freezing, `cy = CY_S8_28_TIGHT`) for ANY `eLast0 ≤ 107`, `G k ≤ 2^40`, `L_lo_sq ≥ 2^{-45}`! -/
theorem step0_s8Dual28_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a q eLast0 ret : Nat} {U : S8TopBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ} {H : ℝ}
    (hslice : SliceAt image myBase (fpS8Dual28Code myBase U))
    (hU : U.SlicesOk image) (hmy : myBase + 97 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k)
    (heLast0 : eLast0 ≤ 107)
    (hGk_le : G k ≤ (2 : ℚ) ^ 40) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + q) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 60 ≤ L_lo_sq)
    (hgs_last0 : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a q B_init B → gsSqQ B (a + q - 1) (by omega) ≤ (2 : ℚ) ^ eLast0)
    (hgs_out0 : ∀ l (hl : l < k), (l < a ∨ a + q ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast0 + 12))
    (hB_mem0 : ∀ r (hr : r < k) c (hc : c < k), getS s0 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hchol0 : FPCholeskyInvTight B_init (fun i j => getS s0 (muTriAddr sb i j) 7)
      (fun i => getS s0 (dEntryAddr sb i) 14) a 384 0 (136 / 100) G)
    (hH_pos : 0 < H)
    (hex_short : ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
      ∃ z : Nat → Int, (∃ t < q, z t ≠ 0) ∧
        ∑ c : Fin k, dualVecOfU B a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2 ≤
          H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol B) (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)))
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    let cyOut := if q ≤ 16 then 10 ^ 18 + CY_U16_DUAL + 50 else CY_S8_28_TIGHT
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s0 sf cyOut cyOut ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (S8WorkMod sb 504) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      SameRowBlock a q B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
      BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) (q - 1) a (a + q - 1) (a + q) a
        (rowToCol B_init) (rowToCol Bf) ∧
      DMUPrefixEq sb a s0 sf := by
  intro cyOut
  let Uany : List (Option Nat) := List.replicate (q + 1) none
  have hUany_ok : ∀ B : Fin k → Fin k → Int, UVecOptValid q (subHalfDev B a q) Uany := fun _ =>
    ⟨by dsimp only [Uany]; exact List.length_replicate, fun m hm v hv => by
      have : getOpt Uany m = none := by unfold getOpt Uany; rw [List.getElem?_replicate, ite_eq_left (by omega)]
      rw [this] at hv; cases hv⟩
  let P0 : State → Prop := uvec16Inv sb k a q haq B_init G Uany false s0
  let Qfinal : State → Prop := fun s =>
    let Bf := stateToMat sb k B_init s
    SameRowBlock a q B_init Bf ∧
    |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
    (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
    (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
    (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
    (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
    FPCholeskyInvTight Bf (fun i j => getS s (muTriAddr sb i j) 7)
      (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
    BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) (q - 1) a (a + q - 1) (a + q) a
      (rowToCol B_init) (rowToCol Bf) ∧
    DMUPrefixEq sb a s0 s
  have hQfinal_mem : ∀ s1 s2, s1.mem = s2.mem → Qfinal s1 → Qfinal s2 := fun s1 s2 hmem hQ => by
    have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
      dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
      funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
      funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hQ
    dsimp only [Qfinal]; rw [hB, hM', hD']
    exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
      h4, h5, h6, h7, h8, dmuPrefixEq_of_mem hmem h9⟩
  have hG73 : G k ≤ (2 : ℚ) ^ 73 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 40 ≤ 73))
  have hL_lb87 : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq := fun ha =>
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 60 ≤ 102))).trans (hL_lb ha)
  have hI0 : P0 s0 := by
    have hB_eq : stateToMat sb k B_init s0 = B_init := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hB_mem0 r.val r.isLt c.val c.isLt
    dsimp only [P0, uvec16Inv]; rw [hB_eq]
    exact ⟨step0_sameRowBlock_refl B_init, rfl, hB_mem0, hgs0, hrow0, hB156_0, hchol0, hUany_ok B_init, dmuPrefixEq_refl sb a s0⟩
  let C : S8DualContract regions image U sb k a q cyOut P0 Qfinal :=
    { hP0_mem := fun _ _ hmem hP => uvec16Inv_mem hmem hP
      hQ_mem := hQfinal_mem
      fast := fun hq16 => by
        obtain ⟨Q1, hc1, hc2⟩ := step0_s8_fast_dual (s_ref := s0) hU mem hk1 hk65 hq2 hq16 haq
          (by omega : eLast0 ≤ 155) hG73 hG_const hL_min hL_gap hL_lb87 hgs_last0 hgs_out0 hH_pos hex_short
        refine ⟨Q1, 10 ^ 18, CY_U16_DUAL, by dsimp only [cyOut]; rw [ite_eq_left hq16], hc1,
          ⟨hQfinal_mem, fun s1 rt hrt hpc1 hra1 hargs hQ1 => ?_⟩⟩
        obtain ⟨sf, rf, hpcf, hmf, hcsf, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hc2.run s1 rt hrt hpc1 hra1 hargs hQ1
        exact ⟨sf, rf, hpcf, hmf, hcsf, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      core := fun hq17 => by
        let Inv : Nat → State → Prop := S8DualCoreInv sb k a q haq B_init G s0
        have hInv_mem : ∀ t s1 s2, s1.mem = s2.mem → Inv t s1 → Inv t s2 :=
          fun _ _ _ hmem hI => s8DualCoreInv_mem hmem hI
        let Q1 : State → Prop := fun s =>
          Inv (q - 10) s ∧
          let B := stateToMat sb k B_init s
          let Gc := step0GEnv B a (q - 10) (by omega) G
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) (a + q) 384 0 (136 / 100) Gc ∧
          (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ (107 + 12)) ∧
          (∀ r (hr : r < 10), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + (q - 10) + r) (by omega)) ∧
          (∀ r (hr : r + 1 < 10), gsSqQ B (a + (q - 10) + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + (q - 10) + r + 1) (by omega)) ∧
          (∀ r (hr : r < 10), ∀ c : Fin k, (B ⟨a + (q - 10) + r, by omega⟩ c).natAbs ≤ 2 ^ ((107 + 18) / 2))
        let Q2 : State → Prop := fun s =>
          Inv (q - 10) s ∧
          let B := stateToMat sb k B_init s
          (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + (q - 10) + i)) ^ ((1 : ℝ) / 10) ≤
            ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (q - 1))
        let Q3 : State → Prop := fun s =>
          Q2 s ∧
          let B := stateToMat sb k B_init s
          let Gc := step0GEnv B a (q - 10) (by omega) G
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) (a + q) 384 0 (136 / 100) Gc ∧
          (∀ r (hr : r + 1 < 10), gsSqQ B (a + (q - 10) + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + (q - 10) + r + 1) (by omega))
        have hQ1_mem : ∀ s1 s2, s1.mem = s2.mem → Q1 s1 → Q1 s2 := fun s1 s2 hmem ⟨hI, h1, h2, h3, h4, h5⟩ => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
            funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
            funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          refine ⟨hInv_mem (q - 10) s1 s2 hmem hI, by rw [hB, hM', hD']; exact h1, by rwa [hB], by rwa [hB], by rwa [hB], by rwa [hB]⟩
        have hQ2_mem : ∀ s1 s2, s1.mem = s2.mem → Q2 s1 → Q2 s2 := fun s1 s2 hmem ⟨hI, h1⟩ => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          exact ⟨hInv_mem (q - 10) s1 s2 hmem hI, by rw [hB]; exact h1⟩
        have hQ3_mem : ∀ s1 s2, s1.mem = s2.mem → Q3 s1 → Q3 s2 := fun s1 s2 hmem ⟨h2, hch, hlv⟩ => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
            funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
            funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          exact ⟨hQ2_mem s1 s2 hmem h2, by rw [hB, hM', hD']; exact hch, by rw [hB]; exact hlv⟩
        refine ⟨Inv, Q1, Q2, Q3, CY_UVEC16 + 10 ^ 18 + 16, 10 ^ 18 + CY_U16_PRIM + 10 ^ 18 + 25,
          10 ^ 18, CY_U16_DUAL, 10 ^ 18, 102006 * 10 ^ 18, ?_, hInv_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        -- Cycle budget
        · dsimp only [cyOut]; rw [ite_eq_right (by omega : ¬q ≤ 16)]
          exact step0_s8Dual28_cy_le hq17 hq28
        -- P0 → Inv 0
        · intro s ⟨hblk, hdet, hBm, hgs, hrow, hB156, hchol_a, _, hdmu⟩
          set B := stateToMat sb k B_init s
          have hmin0 : min 0 (q - 10) = 0 := Nat.zero_min _
          have hGa_pos : 0 < G a := by linarith only [hchol0.hG_ge1 a]
          have hG0_k : step0GEnv B a 0 (by omega) G k = (2 : ℚ) ^ 33 * G a :=
            step0GEnv_ge_end (by omega) (by omega)
          have hG0_le : ∀ r ≤ k, step0GEnv B a 0 (by omega) G r ≤ step0GEnv B a 0 (by omega) G k := fun r hr => by
            rw [hG0_k]
            exact step0GEnv_le_top hchol_a.hdet (by omega) hGa_pos.le hchol0.hG_le hG_const hr (fun _ _ h1 h2 h3 => by omega)
          have hG0_k80 : step0GEnv B a 0 (by omega) G k ≤ (2 : ℚ) ^ 80 := by
            rw [hG0_k, ← hG_const k (by omega)]
            calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
              _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
              _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
          have hchol_0 : FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) (a + 0) 384 0 (136 / 100) (step0GEnv B a 0 (by omega) G) :=
            fpCholeskyInvTight_mono_G (by simpa only [Nat.add_zero] using hchol_a)
              (fun r hr => step0GEnv_lt (by omega) hr)
              (fun r => by
                by_cases hra : r < a
                · rw [step0GEnv_lt (by omega) hra]
                · rw [step0GEnv_ge_end (by omega) (by omega), hG_const r (by omega)]
                  have : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
                  nlinarith only [hGa_pos, this])
              hG0_le (fpCholeskyInvTight_hG_big_80 hk65 hG0_k80)
          have hG0_min : step0GEnv B a (min 0 (q - 10)) (by omega) G = step0GEnv B a 0 (by omega) G :=
            funext fun r => by unfold step0GEnv; simp only [hmin0]
          dsimp only [Inv, S8DualCoreInv]; rw [show stateToMat sb k B_init s = B from rfl, hG0_min, hmin0]
          exact ⟨hblk, hdet, hBm, hgs, hrow, hB156, hchol_a, hchol_0,
            fun _ h => by omega, fun _ h => by omega, fun _ _ h => by omega, fun _ h => by omega, hdmu⟩
        -- Loop 1: 0 ≤ t < q - 16, fpUVec16Primal(a+t, q-t) + fpSizeRedRng(a+t, a+t+1)
        · intro t ht16
          let Qt : State → Prop := fun s =>
            let B := stateToMat sb k B_init s
            SameRowBlock a q B_init B ∧ |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
            (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
            (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
            (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
            (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
            FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
            FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) (step0GEnv B a t (by omega) G) ∧
            (∀ l, l < t + 1 → l < q - 10 →
              gsSq (rowToCol B) (a + l) ≤ ((hmCeil100k (q - l) : ℝ) / 100000) ^ 2 *
                (∏ i ∈ Finset.range (q - l), gsSq (rowToCol B) (a + l + i)) ^ ((1 : ℝ) / ((q - l : Nat) : ℝ))) ∧
            (∀ l (_ : l < t + 1) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
              (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B ∧
              (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
              gsSqQ B (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega)) ∧
            (∀ l (_ : q - 16 ≤ l) (_ : l < t + 1) (_ : l < q - 10), ∀ B'' : Fin k → Fin k → Int,
              (Matrix.of B'').det ≠ 0 →
              (∀ i : Fin k, i.val < a + l + 1 → B'' i = B i) →
              (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
                ∀ col : Fin k, B'' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col) →
              gsSqQ B (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B'' (a + l + 1) (by omega)) ∧
            (∀ l (_ : l < t + 1) (_ : l < q - 10), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 119) ∧
            DMUPrefixEq sb a s0 s
          have hQt_mem : ∀ s1 s2, s1.mem = s2.mem → Qt s1 → Qt s2 := fun s1 s2 hmem hQ => by
            have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
              dsimp only [stateToMat]; split_ifs
              · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
              · rfl
            have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
              funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
              funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hQ
            dsimp only [Qt]; rw [hB, hM', hD']
            exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
              h4, h5, h6, h7, h8, h9, h10, h11, h12, dmuPrefixEq_of_mem hmem h13⟩
          refine ⟨Qt, CY_UVEC16, 10 ^ 18, le_rfl, ?_, ?_⟩
          · refine ⟨hQt_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hI => ?_⟩
            obtain ⟨hchol_t, hGtk, hGt_c, hLm, hLg, hLlb, hgl, hgo⟩ :=
              step0_s8Dual_sub_pre hk1 hq17 hq28 haq (by omega) heLast0 hGk_le hG_const hL_min hL_gap hL_lb
                hgs_last0 hgs_out0 hchol0.hdet (hchol0.hG_ge1 a) hI
            obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, _, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
            set B1 := stateToMat sb k B_init s1
            obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, hdet_s, hBm_f, hgs_f, hrow_f, hB156_f, hchol_tf, hbound_f, hlll_wit, hdmu_s⟩ :=
              step0_uvec16Primal_tight hU.hUVec16P hU.hM hU.hbUVec16P mem hk1 hk65 (by omega : 17 ≤ q - t) (by omega : q - t ≤ 28)
                (by omega : a + t + (q - t) ≤ k) (by decide : 107 ≤ 117) hGtk hGt_c
                (fun ha v hv => hLm ha v (by simpa only [show a + t + (q - t) = a + q by omega] using hv))
                hLg hLlb hgl (fun l hl hout => hgo l hl (by omega))
                hBm1 hgs1 hrow1 hB156_1 hchol_t hrt hpc1 hra1 hx10' hx11' hx12' hx13'
            have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
              dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_f r.val r.isLt c.val c.isLt
            have hdmu_a : DMUPrefixEq sb a s1 sf := dmuPrefixEq_mono (by omega : a ≤ a + t) hdmu_s
            have hchol_af : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
                (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
              step0_chol_prefix_congr hchol_a1 hchol_tf.hdet
                (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_a.1 hdmu_a.2
            obtain ⟨hpref_old, hwit_old, hinter_old, hfr_old⟩ :=
              step0_s8Dual_pres_head haq (by omega) hchol_a1.hdet hchol_tf.hdet hblk_s hpref1 hwit1 hinter1 hfr1
            obtain ⟨Bl, hdetl, hblkl_s, hlovl, hlel⟩ := hlll_wit
            have hfr_t : gsSqQ Bf (a + t) (by omega) ≤ (2 : ℚ) ^ 119 := by
              have hblk_l_all : SameRowBlock a q B_init Bl :=
                step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblkl_s)
              have hlast_l : gsSqQ Bl (a + q - 1) (by omega) ≤ (2 : ℚ) ^ 107 :=
                (hgs_last0 Bl hdetl hblk_l_all).trans (pow_le_pow_right₀ (by norm_num) heLast0)
              have hsieg := step0_siegel_ratio_le (B := Bl) (a := a + t) (b := a + q) haq (fun i hi hai => by
                have := hlovl (i - (a + t)) (by omega)
                simpa only [show a + t + (i - (a + t)) = i by omega, show i + 1 = a + t + (i - (a + t)) + 1 by omega] using this)
                (u := a + t) (v := a + q - 1) le_rfl (by omega) (by omega)
              have hpow27 : (136 / 100 : ℚ) ^ (a + q - 1 - (a + t)) ≤ (136 / 100 : ℚ) ^ 27 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc gsSqQ Bf (a + t) (by omega)
                  ≤ (1002 / 1000 : ℚ) * gsSqQ Bl (a + t) (by omega) := hlel
                _ ≤ (1002 / 1000 : ℚ) * ((136 / 100 : ℚ) ^ (a + q - 1 - (a + t)) * gsSqQ Bl (a + q - 1) (by omega)) :=
                    mul_le_mul_of_nonneg_left hsieg (by norm_num)
                _ ≤ ((1002 / 1000 : ℚ) * (136 / 100 : ℚ) ^ 27) * (2 : ℚ) ^ 107 := by
                    rw [← mul_assoc]
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow27 (by norm_num)) hlast_l (bStar_props Bl hdetl _ _).2.1.le (by positivity)
                _ ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 107 := mul_le_mul_of_nonneg_right s8d_1002_siegel_27_le_4096 (by positivity)
                _ = (2 : ℚ) ^ 119 := by rw [← pow_add]
            have hGt_eq : step0GEnv Bf a t (by omega) G = step0GEnv B1 a t (by omega) G := funext fun r => by
              by_cases hrt' : r < a + t
              · exact step0GEnv_congr_prefix hchol_a1.hdet hchol_tf.hdet (by omega) (by omega) hrt' hrt'
                  (fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
              · rw [step0GEnv_ge_end (by omega) (by omega), step0GEnv_ge_end (by omega) (by omega)]
            refine ⟨sf, rf, hpcf, fun ad had hn => hmf.rdW_eq had (fun hm' => hn (step0_s8WorkMod_mono (by decide : 440 ≤ 448) hm')),
              hcsf, ?_⟩
            dsimp only [Qt]; rw [hBf_eq, hGt_eq]
            refine ⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_s),
              hdet_s.trans hdet1, hBm_f, hgs_f, hrow_f, hB156_f, hchol_af, hchol_tf,
              fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_, fun l hl1 hl2 => by omega, fun l hl1 hl2 => ?_,
              dmuPrefixEq_trans hdmu1 hdmu_a⟩
            · by_cases hlt : l = t
              · subst l; exact hbound_f
              · exact hpref_old l (by omega) hl2
            · by_cases hlt : l = t
              · subst l
                have hblkl_f : SameRowBlock (a + t) (q - t) Bl Bf :=
                  step0_sameRowBlock_trans (step0_sameRowBlock_symm hchol_a1.hdet (by omega) hblkl_s) hblk_s
                exact ⟨Bl, hdetl, hblkl_f, hlovl, hlel⟩
              · exact hwit_old l (by omega) hl2
            · by_cases hlt : l = t
              · subst l; exact hfr_t
              · exact hfr_old l (by omega) hl2
          · exact ⟨hInv_mem (t + 1), fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ =>
              step0_s8Dual_sr_step hU mem hk1 hk65 hq17 hq28 haq (by omega) hGk_le hG_const hL_min hL_gap
                hchol0.hdet hchol0.hG_ge1 hchol0.hG_le hrt hpc1 hra1 hx10' hx11' hx12' hx13' hQ⟩
        -- Loop 2: q - 16 ≤ t < q - 10, LLL(a+t, a+q) + PrimalRaw(a+t, q-t) + SizeRedRng(a+t, a+t+1)
        · intro t ht1 ht2
          let Qt1 : State → Prop := fun s =>
            Inv t s ∧
            let B := stateToMat sb k B_init s
            let Gt := step0GEnv B a t (by omega) G
            FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) (a + q) 384 0 (136 / 100) Gt ∧
            (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ (107 + 12)) ∧
            (∀ r (hr : r < q - t), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + t + r) (by omega)) ∧
            (∀ r (hr : r + 1 < q - t), gsSqQ B (a + t + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + t + r + 1) (by omega)) ∧
            (∀ r (hr : r < q - t), ∀ c : Fin k, (B ⟨a + t + r, by omega⟩ c).natAbs ≤ 2 ^ ((107 + 18) / 2))
          let Qt2 : State → Prop := fun s =>
            let B := stateToMat sb k B_init s
            SameRowBlock a q B_init B ∧ |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
            (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
            (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
            (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
            (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
            FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
            FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) (step0GEnv B a t (by omega) G) ∧
            (∀ l, l < t + 1 → l < q - 10 →
              gsSq (rowToCol B) (a + l) ≤ ((hmCeil100k (q - l) : ℝ) / 100000) ^ 2 *
                (∏ i ∈ Finset.range (q - l), gsSq (rowToCol B) (a + l + i)) ^ ((1 : ℝ) / ((q - l : Nat) : ℝ))) ∧
            (∀ l (_ : l < t + 1) (_ : l < q - 16), ∃ B_lll : Fin k → Fin k → Int,
              (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock (a + l) (q - l) B_lll B ∧
              (∀ r (hr : r + 1 < q - l), gsSqQ B_lll (a + l + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + l + r + 1) (by omega)) ∧
              gsSqQ B (a + l) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B_lll (a + l) (by omega)) ∧
            (∀ l (_ : q - 16 ≤ l) (_ : l < t + 1) (_ : l < q - 10), ∀ B'' : Fin k → Fin k → Int,
              (Matrix.of B'').det ≠ 0 →
              (∀ i : Fin k, i.val < a + l + 1 → B'' i = B i) →
              (∃ c : Fin k → Int, (∀ j : Fin k, a + q ≤ j.val → c j = 0) ∧
                ∀ col : Fin k, B'' ⟨a + l + 1, by omega⟩ col = ∑ j : Fin k, c j * B j col) →
              gsSqQ B (a + l) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B'' (a + l + 1) (by omega)) ∧
            (∀ l (_ : l < t + 1) (_ : l < q - 10), gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 119) ∧
            DMUPrefixEq sb a s0 s
          have hQt1_mem : ∀ s1 s2, s1.mem = s2.mem → Qt1 s1 → Qt1 s2 := fun s1 s2 hmem ⟨hI, h1, h2, h3, h4, h5⟩ => by
            have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
              dsimp only [stateToMat]; split_ifs
              · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
              · rfl
            have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
              funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
              funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            exact ⟨hInv_mem t s1 s2 hmem hI, by rw [hB, hM', hD']; exact h1, by rwa [hB], by rwa [hB], by rwa [hB], by rwa [hB]⟩
          have hQt2_mem : ∀ s1 s2, s1.mem = s2.mem → Qt2 s1 → Qt2 s2 := fun s1 s2 hmem hQ => by
            have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
              dsimp only [stateToMat]; split_ifs
              · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
              · rfl
            have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
              funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
              funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hQ
            dsimp only [Qt2]; rw [hB, hM', hD']
            exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
              h4, h5, h6, h7, h8, h9, h10, h11, h12, dmuPrefixEq_of_mem hmem h13⟩
          refine ⟨Qt1, Qt2, 10 ^ 18, CY_U16_PRIM, 10 ^ 18, le_rfl, ?_, ?_, ?_⟩
          -- LLL(a+t, a+q)
          · refine ⟨hQt1_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13', hx14', hx15'⟩ hI => ?_⟩
            obtain ⟨hchol_t, hGtk, hGt_c, hLm, hLg, hLlb, hgl, hgo⟩ :=
              step0_s8Dual_sub_pre hk1 hq17 hq28 haq (by omega) heLast0 hGk_le hG_const hL_min hL_gap hL_lb
                hgs_last0 hgs_out0 hchol0.hdet (hchol0.hG_ge1 a) hI
            obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, _, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
            set B1 := stateToMat sb k B_init s1
            let Utriv : List (Option Nat) := List.replicate (q - t + 1) none
            have hUt : UVecOptValid (q - t) (subHalfDev B1 (a + t) (q - t)) Utriv :=
              ⟨List.length_replicate, fun m' hm' v hv => by
                have : getOpt Utriv m' = none := by unfold getOpt Utriv; rw [List.getElem?_replicate, ite_eq_left (by omega)]
                rw [this] at hv; cases hv⟩
            have hI_u16 : uvec16Inv sb k (a + t) (q - t) (by omega) B1 (step0GEnv B1 a t (by omega) G) Utriv false s1 s1 := by
              have hB1_eq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
                dsimp only [stateToMat, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
              dsimp only [uvec16Inv]; rw [hB1_eq]
              exact ⟨step0_sameRowBlock_refl B1, rfl, hBm1, hgs1, hrow1, hB156_1, hchol_t, hUt, dmuPrefixEq_refl sb (a + t) s1⟩
            have hlll_call := step0_uvec16_lll_step (U := Utriv) (isRev := false) (s_ref := s1) hU.hM mem hk1 hk65
              (by omega : 1 ≤ q - t) (by omega : q - t ≤ 28) (by omega : a + t + (q - t) ≤ k)
              (by decide : 107 ≤ 155) hGtk hGt_c
              (fun ha v hv => hLm ha v (by simpa only [show a + t + (q - t) = a + q by omega] using hv))
              hLg hLlb hgl (fun l hl hout => hgo l hl (by omega)) (by decide : 72 ≤ 448)
            obtain ⟨sf, rf, hpcf, hmf, hcsf, hQpost⟩ := hlll_call.run s1 rt hrt hpc1 hra1
              ⟨hx10', hx11', hx12', by rw [hx13']; congr 1; omega, hx14', hx15'⟩ hI_u16
            obtain ⟨⟨hblk_s, hdet_s, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_tf, _, hdmu_s⟩, hchol_qf, hgs_f, hlb_f, hlov_f, hrm_f, _⟩ := hQpost
            set Bf := stateToMat sb k B_init sf
            have hBf_eq : stateToMat sb k B1 sf = Bf := funext fun r => funext fun c => by
              dsimp only [stateToMat, Bf, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
            rw [hBf_eq] at hblk_s hdet_s hBm_f hgs_f213 hrow_f hB156_f hchol_tf hchol_qf hgs_f hlb_f hlov_f hrm_f
            have hdmu_a : DMUPrefixEq sb a s1 sf := dmuPrefixEq_mono (by omega : a ≤ a + t) hdmu_s
            have hchol_af : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
                (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
              step0_chol_prefix_congr hchol_a1 hchol_qf.hdet
                (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_a.1 hdmu_a.2
            obtain ⟨hpref_f, hwit_f, hinter_f, hfr_f⟩ :=
              step0_s8Dual_pres_head haq (by omega) hchol_a1.hdet hchol_qf.hdet hblk_s hpref1 hwit1 hinter1 hfr1
            have hGt_eq : step0GEnv Bf a t (by omega) G = step0GEnv B1 a t (by omega) G := funext fun r => by
              by_cases hrt' : r < a + t
              · exact step0GEnv_congr_prefix hchol_a1.hdet hchol_qf.hdet (by omega) (by omega) hrt' hrt'
                  (fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
              · rw [step0GEnv_ge_end (by omega) (by omega), step0GEnv_ge_end (by omega) (by omega)]
            have hmin_t : min t (q - 10) = t := Nat.min_eq_left (by omega)
            have hGt_min : step0GEnv Bf a (min t (q - 10)) (by omega) G = step0GEnv B1 a t (by omega) G :=
              (funext fun r => by unfold step0GEnv; simp only [hmin_t]).trans hGt_eq
            refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
            dsimp only [Qt1, Inv, S8DualCoreInv]
            rw [show stateToMat sb k B_init sf = Bf from rfl, hGt_min, hmin_t, hGt_eq]
            exact ⟨⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_s),
              hdet_s.trans hdet1, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_af, hchol_tf, hpref_f, hwit_f, hinter_f, hfr_f,
              dmuPrefixEq_trans hdmu1 hdmu_a⟩,
              by simpa only [show a + t + (q - t) = a + q by omega] using hchol_qf, hgs_f, hlb_f, hlov_f, hrm_f⟩
          -- PrimalRaw(a+t, q-t) (11 ≤ q - t ≤ 16)
          · refine ⟨hQt2_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ ⟨hI, hchol_q, hgs_f, hlb_f, hlov_f, hrm_f⟩ => ?_⟩
            obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, hchol_t1_min, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
            set B1 := stateToMat sb k B_init s1
            set Gt := step0GEnv B1 a t (by omega) G
            have hmin_t : min t (q - 10) = t := Nat.min_eq_left (by omega)
            have hGt_min : step0GEnv B1 a (min t (q - 10)) (by omega) G = Gt :=
              funext fun r => by dsimp only [Gt]; unfold step0GEnv; simp only [hmin_t]
            have hchol_t1 : FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
                (fun i => getS s1 (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) Gt := by
              rw [hGt_min] at hchol_t1_min; rw [hmin_t] at hchol_t1_min; exact hchol_t1_min
            have hGt80 : Gt k ≤ (2 : ℚ) ^ 80 := by
              dsimp only [Gt]; rw [step0GEnv_ge_end (by omega) (by omega), ← hG_const k (by omega)]
              calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
                _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
                _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
            have hrat0 : ∀ l (hl : l < q - t), gsSqQ B1 (a + t) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B1 (a + t + l) (by omega) := fun l hl => by
              have hs := step0_siegel_ratio_le (B := B1) (a := a + t) (b := a + q) haq (fun i hi hai => by
                have := hlov_f (i - (a + t)) (by omega)
                simpa only [show a + t + (i - (a + t)) = i by omega, show i + 1 = a + t + (i - (a + t)) + 1 by omega] using this)
                (u := a + t) (v := a + t + l) le_rfl (by omega) (by omega)
              exact hs.trans (mul_le_mul_of_nonneg_right
                ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + t + l - (a + t) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
                (bStar_props B1 hchol_q.hdet (a + t + l) (by omega)).2.1.le)
            have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < q - t),
                gsSqQ B1 (a + t + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + t + r) (by omega) := fun l r hl hr => by
              have hs := step0_siegel_ratio_le (B := B1) (a := a + t) (b := a + q) haq (fun i hi hai => by
                have := hlov_f (i - (a + t)) (by omega)
                simpa only [show a + t + (i - (a + t)) = i by omega, show i + 1 = a + t + (i - (a + t)) + 1 by omega] using this)
                (u := a + t + l) (v := a + t + r) (by omega) (by omega) (by omega)
              exact hs.trans (mul_le_mul_of_nonneg_right
                ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + t + r - (a + t + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
                (bStar_props B1 hchol_q.hdet (a + t + r) (by omega)).2.1.le)
            let Hm : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma (((q - t : Nat) : ℝ) / 2 + 2)) ^ ((2 : ℝ) / ((q - t : Nat) : ℝ)))
            have hHm_pos : 0 < Hm := Real.sqrt_pos.mpr (by
              have hg : 0 < Real.Gamma (((q - t : Nat) : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
              have hpi : 0 < Real.pi := Real.pi_pos; positivity)
            have hHm_sq : Hm ^ 2 = (2 / Real.pi) * (Real.Gamma (((q - t : Nat) : ℝ) / 2 + 2)) ^ ((2 : ℝ) / ((q - t : Nat) : ℝ)) :=
              Real.sq_sqrt (by have hg : 0 < Real.Gamma (((q - t : Nat) : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
                               have hpi : 0 < Real.pi := Real.pi_pos; positivity)
            obtain ⟨y_ex, hy_nz, hy_le1, hy_le2⟩ :=
              exists_short_primal_blichfeldt (R := B1) (a := a + t) (q := q - t) (by omega) (by omega) hchol_q.hdet
            have hchol_sub : FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
                (fun i => getS s1 (dEntryAddr sb i) 14) (a + t + (q - t)) 384 0 (136 / 100) Gt := by
              simpa only [show a + t + (q - t) = a + q by omega] using hchol_q
            obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, hmin_prim⟩ :=
              step0_primalSvpRaw_tight hU.hM.hPrimRaw hU.hM.hS (by have := hU.hM.hbPrimRaw; omega) mem hk1 hk65
                (by omega : a + t + (q - t) ≤ k) (by omega : 2 ≤ q - t) (by omega : q - t ≤ 28) (by decide : (107 + 18) / 2 ≤ 156)
                hchol_sub hGt80 hgs1 hlb_f hrat0 hrat_all hrm_f
                (fun r hr => step0_aBound16_lt_10100 r (by omega))
                (step0_rtop_lll16_primal_wide (by omega : 1 ≤ q - t) (by omega : q - t ≤ 16) (by omega) hk65 hchol_sub hGt80 hgs1 hlb_f hlov_f)
                hHm_pos ⟨y_ex, hy_nz, hy_le1, by rw [hHm_sq]; exact hy_le2⟩
                (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
            have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
              dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
            have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
              rw [hz, abs_zero] at hdet_sf_abs; exact hchol_q.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
            have hrm_sf_e : ∀ r' (hr' : r' < q - t), ∀ c : Fin k, (Bf ⟨a + t + r', by omega⟩ c).natAbs ≤ 2 ^ (14 + (107 + 18) / 2) := fun r' hr' c => by
              have h1 := hrm_sf r' hr' c; rw [ite_eq_left (by omega : q - t ≤ 16)] at h1; exact h1
            obtain ⟨hblk_f, hgs_f213, hrow_f, hB156_f⟩ :=
              step0_raw_post_inv_bounds hk65 haq (by omega) (by omega) (by decide : 14 + (107 + 18) / 2 ≤ 103)
                hchol_q.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs1
            have hdmu_t : DMUPrefixEq sb (a + t) s1 sf :=
              dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf
            have hdmu_a : DMUPrefixEq sb a s1 sf := dmuPrefixEq_mono (by omega : a ≤ a + t) hdmu_t
            have hchol_af : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
                (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
              step0_chol_prefix_congr hchol_a1 hdet_fnz (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_a.1 hdmu_a.2
            have hchol_tf : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
                (fun i => getS sf (dEntryAddr sb i) 14) (a + t) 384 0 (136 / 100) Gt :=
              step0_chol_prefix_congr hchol_t1 hdet_fnz (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ hia) hdmu_t.1 hdmu_t.2
            have hGt_eq : step0GEnv Bf a t (by omega) G = Gt := funext fun r => by
              by_cases hrt' : r < a + t
              · exact step0GEnv_congr_prefix hchol_a1.hdet hdet_fnz (by omega) (by omega) hrt' hrt'
                  (fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
              · dsimp only [Gt]; rw [step0GEnv_ge_end (by omega) (by omega), step0GEnv_ge_end (by omega) (by omega)]
            obtain ⟨hpref_old, hwit_old, hinter_old, hfr_old⟩ :=
              step0_s8Dual_pres_head haq (by omega) hchol_a1.hdet hdet_fnz hblk_s hpref1 hwit1 hinter1 hfr1
            have hbound_t : gsSq (rowToCol Bf) (a + t) ≤ ((hmCeil100k (q - t) : ℝ) / 100000) ^ 2 *
                (∏ i ∈ Finset.range (q - t), gsSq (rowToCol Bf) (a + t + i)) ^ ((1 : ℝ) / ((q - t : Nat) : ℝ)) := by
              have h1 := step0_gsSq_first_of_primalBlockStep hchol_q.hdet hdet_fnz (by omega) (by omega)
                (mul_pos hHm_pos (Real.sqrt_pos.mpr (by norm_num))) hblk_s hbstep
              have h2 := step0_blich_10_16_eff_le_hmCeil (by omega : 10 ≤ q - t) (by omega : q - t ≤ 16)
              exact h1.trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (mul_nonneg hHm_pos.le (Real.sqrt_nonneg _)) h2 2)
                (Real.rpow_nonneg (Finset.prod_nonneg fun i hi => by
                  have := Finset.mem_range.mp hi
                  rw [gsSq_rowToCol_eq_gsSqQ Bf hdet_fnz (by omega)]
                  exact_mod_cast (bStar_props Bf hdet_fnz _ _).2.1.le) _))
            have hfr_t : gsSqQ Bf (a + t) (by omega) ≤ (2 : ℚ) ^ 119 := by
              have hle_b1 : gsSqQ Bf (a + t) (by omega) ≤ (1002 / 1000 : ℚ) * gsSqQ B1 (a + t) (by omega) := by
                have hy0 : ∃ r' < q - t, (fun j => if j = 0 then (1 : Int) else 0) r' ≠ 0 := ⟨0, by omega, by decide⟩
                have hmin0 := hmin_prim (fun j => if j = 0 then (1 : Int) else 0) hy0
                have hqf0 : fpProjQForm B1 (a + t) (q - t) (by omega) (fun j => if j = 0 then (1 : Int) else 0) =
                    gsSqQ B1 (a + t) (by omega) := by
                  unfold fpProjQForm
                  rw [Finset.sum_eq_single 0
                    (fun r' hr' hne => by
                      have hr'' := Finset.mem_range.mp hr'
                      dsimp only; rw [dite_eq_left hr'', if_neg hne, Int.cast_zero, zero_add,
                          Finset.sum_eq_zero (fun j' hj' => by
                            have := Finset.mem_Ico.mp hj'
                            rw [dite_eq_left this.2, if_neg (by omega), Int.cast_zero, zero_mul]),
                          zero_pow (by decide), mul_zero])
                    (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
                  dsimp only
                  rw [dite_eq_left (by omega), if_pos rfl, Int.cast_one,
                      Finset.sum_eq_zero (fun j' hj' => by
                        have := Finset.mem_Ico.mp hj'
                        rw [dite_eq_left this.2, if_neg (by omega), Int.cast_zero, zero_mul]),
                      show (1 : ℚ) + 0 = 1 by norm_num, one_pow, mul_one]
                  congr 1
                rw [gsSq_rowToCol_eq_gsSqQ Bf hdet_fnz (by omega), hqf0] at hmin0
                have hcast : (((1002 / 1000 : ℚ) * gsSqQ B1 (a + t) (by omega) : ℚ) : ℝ) =
                    (1002 / 1000 : ℝ) * (gsSqQ B1 (a + t) (by omega) : ℝ) := by push_cast; rfl
                exact Rat.cast_le.mp (hcast.symm ▸ hmin0)
              have hsieg := step0_siegel_ratio_le (B := B1) (a := a + t) (b := a + q) haq (fun i hi hai => by
                have := hlov_f (i - (a + t)) (by omega)
                simpa only [show a + t + (i - (a + t)) = i by omega, show i + 1 = a + t + (i - (a + t)) + 1 by omega] using this)
                (u := a + t) (v := a + q - 1) le_rfl (by omega) (by omega)
              have hlast1 : gsSqQ B1 (a + q - 1) (by omega) ≤ (2 : ℚ) ^ 107 :=
                (hgs_last0 B1 hchol_q.hdet hblk1).trans (pow_le_pow_right₀ (by norm_num) heLast0)
              have hpow27 : (136 / 100 : ℚ) ^ (a + q - 1 - (a + t)) ≤ (136 / 100 : ℚ) ^ 27 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              calc gsSqQ Bf (a + t) (by omega)
                  ≤ (1002 / 1000 : ℚ) * gsSqQ B1 (a + t) (by omega) := hle_b1
                _ ≤ (1002 / 1000 : ℚ) * ((136 / 100 : ℚ) ^ (a + q - 1 - (a + t)) * gsSqQ B1 (a + q - 1) (by omega)) :=
                    mul_le_mul_of_nonneg_left hsieg (by norm_num)
                _ ≤ ((1002 / 1000 : ℚ) * (136 / 100 : ℚ) ^ 27) * (2 : ℚ) ^ 107 := by
                    rw [← mul_assoc]
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow27 (by norm_num)) hlast1 (bStar_props B1 hchol_q.hdet _ _).2.1.le (by positivity)
                _ ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 107 := mul_le_mul_of_nonneg_right s8d_1002_siegel_27_le_4096 (by positivity)
                _ = (2 : ℚ) ^ 119 := by rw [← pow_add]
            refine ⟨sf, rf.mono (step0_cyU16Prim_le hk65 (by omega) (by omega)) (step0_cyU16Prim_le hk65 (by omega) (by omega)),
              hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
                (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
              hcsf, ?_⟩
            dsimp only [Qt2]; rw [hBf_eq, hGt_eq]
            refine ⟨hblk_f, hdet_sf_abs.trans hdet1, hBm_sf, hgs_f213, hrow_f, hB156_f, hchol_af, hchol_tf,
              fun l hl1 hl2 => ?_, fun l hl1 hl2 => hwit_old l (by omega) hl2,
              fun l hl1 hl2 hl3 B'' hdet'' hfix'' hspan'' => ?_, fun l hl1 hl2 => ?_,
              dmuPrefixEq_trans hdmu1 hdmu_a⟩
            · by_cases hlt : l = t
              · subst l; exact hbound_t
              · exact hpref_old l (by omega) hl2
            · by_cases hlt : l = t
              · subst l
                exact step0_codim1_primal_interlace_sub hchol_q.hdet hdet_fnz hdet'' (by omega : 2 ≤ q - t) (by omega)
                  hblk_s hfix'' (by
                    obtain ⟨c, hc0, hc⟩ := hspan''
                    exact ⟨c, fun j hj => hc0 j (by omega), hc⟩) hmin_prim
              · exact hinter_old l hl1 (by omega) hl3 B'' hdet'' hfix'' hspan''
            · by_cases hlt : l = t
              · subst l; exact hfr_t
              · exact hfr_old l (by omega) hl2
          -- SizeRedRng(a+t, a+t+1)
          · exact ⟨hInv_mem (t + 1), fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ =>
              step0_s8Dual_sr_step hU mem hk1 hk65 hq17 hq28 haq ht2 hGk_le hG_const hL_min hL_gap
                hchol0.hdet hchol0.hG_ge1 hchol0.hG_le hrt hpc1 hra1 hx10' hx11' hx12' hx13' hQ⟩
        -- Core-10 Step 1: LLL(a + (q - 10), a + q)
        · refine ⟨hQ1_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13', hx14', hx15'⟩ hI => ?_⟩
          obtain ⟨hchol_t, hGtk, hGt_c, hLm, hLg, hLlb, hgl, hgo⟩ :=
            step0_s8Dual_sub_pre hk1 hq17 hq28 haq le_rfl heLast0 hGk_le hG_const hL_min hL_gap hL_lb
              hgs_last0 hgs_out0 hchol0.hdet (hchol0.hG_ge1 a) hI
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, _, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          let Utriv : List (Option Nat) := List.replicate (10 + 1) none
          have hUt : UVecOptValid 10 (subHalfDev B1 (a + (q - 10)) 10) Utriv :=
            ⟨List.length_replicate, fun m' hm' v hv => by
              have : getOpt Utriv m' = none := by unfold getOpt Utriv; rw [List.getElem?_replicate, ite_eq_left (by omega)]
              rw [this] at hv; cases hv⟩
          have hI_u16 : uvec16Inv sb k (a + (q - 10)) 10 (by omega) B1 (step0GEnv B1 a (q - 10) (by omega) G) Utriv false s1 s1 := by
            have hB1_eq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
              dsimp only [stateToMat, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
            dsimp only [uvec16Inv]; rw [hB1_eq]
            exact ⟨step0_sameRowBlock_refl B1, rfl, hBm1, hgs1, hrow1, hB156_1, hchol_t, hUt, dmuPrefixEq_refl sb (a + (q - 10)) s1⟩
          have hlll_call := step0_uvec16_lll_step (U := Utriv) (isRev := false) (s_ref := s1) hU.hM mem hk1 hk65
            (by decide : 1 ≤ 10) (by decide : 10 ≤ 28) (by omega : a + (q - 10) + 10 ≤ k)
            (by decide : 107 ≤ 155) hGtk hGt_c
            (fun ha v hv => hLm ha v (by simpa only [show a + (q - 10) + 10 = a + q by omega] using hv))
            hLg hLlb
            (fun B' hdet' hblk' => by
              have h1 := hgl B' hdet' (by simpa only [show q - (q - 10) = 10 by omega] using hblk')
              simpa only [show a + (q - 10) + (q - (q - 10)) - 1 = a + (q - 10) + 10 - 1 by omega] using h1)
            (fun l hl hout => hgo l hl (by omega)) (by decide : 72 ≤ 448)
          obtain ⟨sf, rf, hpcf, hmf, hcsf, hQpost⟩ := hlll_call.run s1 rt hrt hpc1 hra1
            ⟨hx10', hx11', hx12', by rw [hx13']; congr 1; omega, hx14', hx15'⟩ hI_u16
          obtain ⟨⟨hblk_s, hdet_s, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_tf, _, hdmu_s⟩, hchol_qf, hgs_f, hlb_f, hlov_f, hrm_f, _⟩ := hQpost
          set Bf := stateToMat sb k B_init sf
          have hBf_eq : stateToMat sb k B1 sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat, Bf, B1]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
          rw [hBf_eq] at hblk_s hdet_s hBm_f hgs_f213 hrow_f hB156_f hchol_tf hchol_qf hgs_f hlb_f hlov_f hrm_f
          have hdmu_a : DMUPrefixEq sb a s1 sf := dmuPrefixEq_mono (by omega : a ≤ a + (q - 10)) hdmu_s
          have hchol_af : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol_a1 hchol_qf.hdet
              (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_a.1 hdmu_a.2
          have hblk_s' : SameRowBlock (a + (q - 10)) (q - (q - 10)) B1 Bf := by
            simpa only [show q - (q - 10) = 10 by omega] using hblk_s
          obtain ⟨hpref_f, hwit_f, hinter_f, hfr_f⟩ :=
            step0_s8Dual_pres_head haq le_rfl hchol_a1.hdet hchol_qf.hdet hblk_s' hpref1 hwit1 hinter1 hfr1
          have hGt_eq : step0GEnv Bf a (q - 10) (by omega) G = step0GEnv B1 a (q - 10) (by omega) G := funext fun r => by
            by_cases hrt' : r < a + (q - 10)
            · exact step0GEnv_congr_prefix hchol_a1.hdet hchol_qf.hdet (by omega) (by omega) hrt' hrt'
                (fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
            · rw [step0GEnv_ge_end (by omega) (by omega), step0GEnv_ge_end (by omega) (by omega)]
          have hGt_min : step0GEnv Bf a (min (q - 10) (q - 10)) (by omega) G = step0GEnv B1 a (q - 10) (by omega) G :=
            (funext fun r => by unfold step0GEnv; simp only [min_self]).trans hGt_eq
          refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
          dsimp only [Q1, Inv, S8DualCoreInv]
          rw [show stateToMat sb k B_init sf = Bf from rfl, hGt_min, min_self, hGt_eq]
          exact ⟨⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_s),
            hdet_s.trans hdet1, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_af, hchol_tf, hpref_f, hwit_f, hinter_f, hfr_f,
            dmuPrefixEq_trans hdmu1 hdmu_a⟩,
            by simpa only [show a + (q - 10) + 10 = a + q by omega] using hchol_qf, hgs_f, hlb_f, hlov_f, hrm_f⟩
        -- Core-10 Step 2: DualRaw(a + (q - 10), 10)
        · refine ⟨hQ2_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ ⟨hI, hchol_q, hgs_f, hlb_f, hlov_f, hrm_f⟩ => ?_⟩
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, hchol_t1_min, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          set Gc := step0GEnv B1 a (q - 10) (by omega) G
          have hGc_min : step0GEnv B1 a (min (q - 10) (q - 10)) (by omega) G = Gc :=
            funext fun r => by dsimp only [Gc]; unfold step0GEnv; simp only [min_self]
          have hchol_t1 : FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
              (fun i => getS s1 (dEntryAddr sb i) 14) (a + (q - 10)) 384 0 (136 / 100) Gc := by
            rw [hGc_min] at hchol_t1_min; rw [min_self] at hchol_t1_min; exact hchol_t1_min
          have hGc80 : Gc k ≤ (2 : ℚ) ^ 80 := by
            dsimp only [Gc]; rw [step0GEnv_ge_end (by omega) (by omega), ← hG_const k (by omega)]
            calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
              _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
              _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
          have hrat_last : ∀ l (hl : l < 10), gsSqQ B1 (a + (q - 10) + l) (by omega) ≤
              (if 10 ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B1 (a + (q - 10) + (10 - 1)) (by omega) := fun l hl => by
            rw [ite_eq_left (by decide : 10 ≤ 16)]
            have hs := step0_siegel_ratio_le (B := B1) (a := a + (q - 10)) (b := a + q) haq (fun i hi hai => by
              have := hlov_f (i - (a + (q - 10))) (by omega)
              simpa only [show a + (q - 10) + (i - (a + (q - 10))) = i by omega,
                show i + 1 = a + (q - 10) + (i - (a + (q - 10))) + 1 by omega] using this)
              (u := a + (q - 10) + l) (v := a + (q - 10) + (10 - 1)) (by omega) (by omega) (by omega)
            exact hs.trans (mul_le_mul_of_nonneg_right
              ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + (q - 10) + (10 - 1) - (a + (q - 10) + l) ≤ 15)).trans step0_siegel_pow_15_le)
              (bStar_props B1 hchol_q.hdet _ _).2.1.le)
          have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < 10),
              gsSqQ B1 (a + (q - 10) + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + (q - 10) + r) (by omega) := fun l r hl hr => by
            have hs := step0_siegel_ratio_le (B := B1) (a := a + (q - 10)) (b := a + q) haq (fun i hi hai => by
              have := hlov_f (i - (a + (q - 10))) (by omega)
              simpa only [show a + (q - 10) + (i - (a + (q - 10))) = i by omega,
                show i + 1 = a + (q - 10) + (i - (a + (q - 10))) + 1 by omega] using this)
              (u := a + (q - 10) + l) (v := a + (q - 10) + r) (by omega) (by omega) (by omega)
            exact hs.trans (mul_le_mul_of_nonneg_right
              ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + (q - 10) + r - (a + (q - 10) + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
              (bStar_props B1 hchol_q.hdet _ _).2.1.le)
          let H10 : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((10 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (10 : ℝ)))
          have hH10_pos : 0 < H10 := Real.sqrt_pos.mpr (by
            have hg : 0 < Real.Gamma ((10 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
            have hpi : 0 < Real.pi := Real.pi_pos; positivity)
          have hH10_sq : H10 ^ 2 = (2 / Real.pi) * (Real.Gamma ((10 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (10 : ℝ)) :=
            Real.sq_sqrt (by have hg : 0 < Real.Gamma ((10 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
                             have hpi : 0 < Real.pi := Real.pi_pos; positivity)
          obtain ⟨z_ex, hz_nz, hz_le⟩ :=
            exists_short_dual_blichfeldt (R := B1) (a := a + (q - 10)) (q := 10) (by decide) (by omega) hchol_q.hdet
          have hchol_sub : FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
              (fun i => getS s1 (dEntryAddr sb i) 14) (a + (q - 10) + 10) 384 0 (136 / 100) Gc := by
            simpa only [show a + (q - 10) + 10 = a + q by omega] using hchol_q
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
            step0_dualSvpRaw_tight hU.hM.hDualRaw hU.hM.hS (by have := hU.hM.hbDualRaw; omega) mem hk1 hk65
              (by omega : a + (q - 10) + 10 ≤ k) (by decide : 2 ≤ 10) (by decide : 10 ≤ 28) (by decide : (107 + 18) / 2 ≤ 156)
              hchol_sub hGc80 hgs1 hlb_f hrat_last hrat_all hrm_f
              (fun r hr => step0_aBound16_lt_10100 r (by omega))
              (step0_rtop_lll16_dual_wide (by decide : 2 ≤ 10) (by decide : 10 ≤ 16) (by omega) hk65 hchol_sub hGc80 hgs1 hlb_f hlov_f)
              hH10_pos ⟨z_ex, hz_nz, by rw [hH10_sq]; exact hz_le⟩
              (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
          have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
          have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
            rw [hz, abs_zero] at hdet_sf_abs; exact hchol_q.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
          have hrm_sf_e : ∀ r' (hr' : r' < 10), ∀ c : Fin k, (Bf ⟨a + (q - 10) + r', by omega⟩ c).natAbs ≤ 2 ^ (13 + (107 + 18) / 2) := fun r' hr' c => by
            simpa only [show 10 ≤ 16 by decide, ↓reduceIte] using hrm_sf r' hr' c
          obtain ⟨hblk_f, hgs_f213, hrow_f, hB156_f⟩ :=
            step0_raw_post_inv_bounds hk65 haq (by omega) (by omega) (by decide : 13 + (107 + 18) / 2 ≤ 103)
              hchol_q.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs1
          have hdmu_c : DMUPrefixEq sb (a + (q - 10)) s1 sf :=
            dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf
          have hdmu_a : DMUPrefixEq sb a s1 sf := dmuPrefixEq_mono (by omega : a ≤ a + (q - 10)) hdmu_c
          have hchol_af : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol_a1 hdet_fnz (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_a.1 hdmu_a.2
          have hchol_tf : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
              (fun i => getS sf (dEntryAddr sb i) 14) (a + (q - 10)) 384 0 (136 / 100) Gc :=
            step0_chol_prefix_congr hchol_t1 hdet_fnz (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ hia) hdmu_c.1 hdmu_c.2
          have hGc_eq : step0GEnv Bf a (q - 10) (by omega) G = Gc := funext fun r => by
            by_cases hrt' : r < a + (q - 10)
            · exact step0GEnv_congr_prefix hchol_a1.hdet hdet_fnz (by omega) (by omega) hrt' hrt'
                (fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
            · dsimp only [Gc]; rw [step0GEnv_ge_end (by omega) (by omega), step0GEnv_ge_end (by omega) (by omega)]
          have hblk_s' : SameRowBlock (a + (q - 10)) (q - (q - 10)) B1 Bf := by
            simpa only [show q - (q - 10) = 10 by omega] using hblk_s
          obtain ⟨hpref_f, hwit_f, hinter_f, hfr_f⟩ :=
            step0_s8Dual_pres_head haq le_rfl hchol_a1.hdet hdet_fnz hblk_s' hpref1 hwit1 hinter1 hfr1
          have hcore10 : (∏ i ∈ Finset.range 10, gsSq (rowToCol Bf) (a + (q - 10) + i)) ^ ((1 : ℝ) / 10) ≤
              ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol Bf) (a + (q - 1)) := by
            have h1 := step0_gsSq_last_of_dualBlockStep hchol_q.hdet hdet_fnz (by decide : 1 ≤ 10) (by omega)
              (mul_pos hH10_pos (Real.sqrt_pos.mpr (by norm_num))) hblk_s hbstep
            have h2 := step0_blich_10_16_eff_le_hmCeil le_rfl (by decide : 10 ≤ 16)
            have heq_idx : a + (q - 10) + (10 - 1) = a + (q - 1) := by omega
            rw [heq_idx] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (mul_nonneg hH10_pos.le (Real.sqrt_nonneg _)) h2 2)
              (by rw [gsSq_rowToCol_eq_gsSqQ Bf hdet_fnz (by omega)]; exact_mod_cast (bStar_props Bf hdet_fnz _ _).2.1.le))
          have hGc_min : step0GEnv Bf a (min (q - 10) (q - 10)) (by omega) G = Gc :=
            (funext fun r => by unfold step0GEnv; simp only [min_self]).trans hGc_eq
          refine ⟨sf, rf.mono (step0_cyU16Dual_le hk65 (by decide) (by decide)) (step0_cyU16Dual_le hk65 (by decide) (by decide)),
            hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
              (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
            hcsf, ?_⟩
          dsimp only [Q2, Inv, S8DualCoreInv]; rw [hBf_eq, hGc_min, min_self]
          exact ⟨⟨hblk_f, hdet_sf_abs.trans hdet1, hBm_sf, hgs_f213, hrow_f, hB156_f, hchol_af, hchol_tf, hpref_f, hwit_f, hinter_f, hfr_f,
            dmuPrefixEq_trans hdmu1 hdmu_a⟩, hcore10⟩
        -- Core-10 Step 3: LLL(a + (q - 10), a + q) preserving hcore10 via bD(a + q - 1) non-increasing!
        · refine ⟨hQ3_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13', hx14', hx15'⟩ ⟨hI, hcore1⟩ => ?_⟩
          obtain ⟨hchol_t, hGtk, hGt_c, hLm, hLg, _, _, hgo⟩ :=
            step0_s8Dual_sub_pre hk1 hq17 hq28 haq le_rfl heLast0 hGk_le hG_const hL_min hL_gap hL_lb
              hgs_last0 hgs_out0 hchol0.hdet (hchol0.hG_ge1 a) hI
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, _, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hBf_def, hblk_s, hdet_s, hBm_f, hgs_f213, hrow_f, hB156_f, hlov_f, hchol_f, hchol_tf, hbD_f, hdmu_s⟩ :=
            step0_lll_block_bD_spec hU.hM mem hk1 hk65 (by decide : 1 ≤ 10) (by omega : a + (q - 10) + 10 ≤ k)
              hGtk hGt_c
              (fun ha v hv => hLm ha v (by simpa only [show a + (q - 10) + 10 = a + q by omega] using hv))
              (fun ha => (hgo (a + (q - 10) - 1) (by omega) (Or.inl (by omega))).trans (pow_le_pow_right₀ (by norm_num) (by decide : 107 + 12 ≤ 211)))
              hLg hBm1 hgs1 hrow1 hB156_1 hchol_t (by decide : 72 ≤ 448)
              hrt hpc1 hra1 hx10' hx11' hx12' (by rw [hx13']; congr 1; omega) hx14' hx15'
          have hBf_eq : stateToMat sb k B_init sf = Bf := by
            rw [hBf_def]; funext r c; dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
          have hdmu_a : DMUPrefixEq sb a s1 sf := dmuPrefixEq_mono (by omega : a ≤ a + (q - 10)) hdmu_s
          have hchol_af : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol_a1 hchol_f.hdet
              (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_a.1 hdmu_a.2
          have hblk_s' : SameRowBlock (a + (q - 10)) (q - (q - 10)) B1 Bf := by
            simpa only [show q - (q - 10) = 10 by omega] using hblk_s
          obtain ⟨hpref_f, hwit_f, hinter_f, hfr_f⟩ :=
            step0_s8Dual_pres_head haq le_rfl hchol_a1.hdet hchol_f.hdet hblk_s' hpref1 hwit1 hinter1 hfr1
          have hgs_last_ge : gsSq (rowToCol B1) (a + (q - 1)) ≤ gsSq (rowToCol Bf) (a + (q - 1)) := by
            rw [gsSq_rowToCol_eq_gsSqQ B1 hchol_a1.hdet (by omega), gsSq_rowToCol_eq_gsSqQ Bf hchol_f.hdet (by omega)]
            have hbD_eq : bD (gramMat Bf) (a + q) = bD (gramMat B1) (a + q) := by
              have h := (step0_bD_congr_block hchol_a1.hdet hchol_f.hdet hblk_s (by omega)).2
              simpa only [show a + (q - 10) + 10 = a + q by omega] using h
            have hbD_le : bD (gramMat Bf) (a + q - 1) ≤ bD (gramMat B1) (a + q - 1) :=
              hbD_f (a + q - 1) (by omega)
            have hsplit : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
                (bD (gramMat M) (a + q) : ℚ) = (bD (gramMat M) (a + q - 1) : ℚ) * gsSqQ M (a + (q - 1)) (by omega) := fun M hM => by
              have h1 : bD (gramMat M) (a + q) = bD (gramMat M) ((a + q - 1) + 1) := by congr 1; omega
              rw [h1, bD_eq_prod_gsSqQ M hM (by omega), bD_eq_prod_gsSqQ M hM (by omega : a + q - 1 ≤ k),
                  Fin.prod_univ_castSucc]
              congr 1; simp only [Fin.val_last]; congr 1; omega
            have h1 := hsplit B1 hchol_a1.hdet
            have h2 := hsplit Bf hchol_f.hdet
            have hb1_pos : (0 : ℚ) < (bD (gramMat B1) (a + q - 1) : ℚ) := by
              rw [bD_eq_prod_gsSqQ B1 hchol_a1.hdet (by omega)]
              exact Finset.prod_pos fun i _ => (bStar_props B1 hchol_a1.hdet i.val (by omega)).2.1
            have hbf_pos : (0 : ℚ) < (bD (gramMat Bf) (a + q - 1) : ℚ) := by
              rw [bD_eq_prod_gsSqQ Bf hchol_f.hdet (by omega)]
              exact Finset.prod_pos fun i _ => (bStar_props Bf hchol_f.hdet i.val (by omega)).2.1
            have hbD_eqQ : (bD (gramMat Bf) (a + q) : ℚ) = (bD (gramMat B1) (a + q) : ℚ) := by exact_mod_cast hbD_eq
            have hbD_leQ : (bD (gramMat Bf) (a + q - 1) : ℚ) ≤ (bD (gramMat B1) (a + q - 1) : ℚ) := by exact_mod_cast hbD_le
            have hQ : gsSqQ B1 (a + (q - 1)) (by omega) ≤ gsSqQ Bf (a + (q - 1)) (by omega) := by
              nlinarith only [h1, h2, hbD_eqQ, hbD_leQ, hb1_pos, hbf_pos, (bStar_props B1 hchol_a1.hdet (a + (q - 1)) (by omega)).2.1]
            exact_mod_cast hQ
          have hcore_f : (∏ i ∈ Finset.range 10, gsSq (rowToCol Bf) (a + (q - 10) + i)) ^ ((1 : ℝ) / 10) ≤
              ((hmCeil100k 10 : ℝ) / 100000) ^ 2 * gsSq (rowToCol Bf) (a + (q - 1)) := by
            rw [step0_gsSq_prod_congr_block hchol_a1.hdet hchol_f.hdet hblk_s (by omega)]
            exact hcore1.trans (mul_le_mul_of_nonneg_left hgs_last_ge (sq_nonneg _))
          have hGc_eq : step0GEnv Bf a (q - 10) (by omega) G = step0GEnv B1 a (q - 10) (by omega) G := funext fun r => by
            by_cases hrt' : r < a + (q - 10)
            · exact step0GEnv_congr_prefix hchol_a1.hdet hchol_f.hdet (by omega) (by omega) hrt' hrt'
                (fun i hi hir => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega))
            · rw [step0GEnv_ge_end (by omega) (by omega), step0GEnv_ge_end (by omega) (by omega)]
          have hGc_min : step0GEnv Bf a (min (q - 10) (q - 10)) (by omega) G = step0GEnv B1 a (q - 10) (by omega) G :=
            (funext fun r => by unfold step0GEnv; simp only [min_self]).trans hGc_eq
          refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
          dsimp only [Q3, Q2, Inv, S8DualCoreInv]; rw [hBf_eq, hGc_min, min_self, hGc_eq]
          exact ⟨⟨⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub (by omega) (by omega) hblk_s),
            hdet_s.trans hdet1, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_af, hchol_tf, hpref_f, hwit_f, hinter_f, hfr_f,
            dmuPrefixEq_trans hdmu1 hdmu_a⟩,
            hcore_f⟩, by simpa only [show a + (q - 10) + 10 = a + q by omega] using hchol_f, hlov_f⟩
        -- Final DualRaw(a, q) (`17 ≤ q ≤ 28`, `M_exp = 62`, post `|Bf| ≤ 2^80 ≤ 2^103`)!
        · refine ⟨hQfinal_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ ⟨⟨hI, hcore1⟩, hchol_q, hlov10⟩ => ?_⟩
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, _, hpref1, hwit1, hinter1, hfr1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          set Gc := step0GEnv B1 a (q - 10) (by omega) G
          have hGc80 : Gc k ≤ (2 : ℚ) ^ 80 := by
            dsimp only [Gc]; rw [step0GEnv_ge_end (by omega) (by omega), ← hG_const k (by omega)]
            calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
              _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
              _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
          have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < q),
              gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
            have htele : ∀ d (_ : a + l + d < a + q),
                gsSqQ B1 (a + l) (by omega) * Gc (a + l) ≤
                  (136 / 100 : ℚ) ^ d * (gsSqQ B1 (a + l + d) (by omega) * Gc (a + l + d)) := by
              intro d; induction d with
              | zero => intro _; rw [pow_zero, one_mul]; exact le_of_eq (by congr 1)
              | succ d ih =>
                intro hd
                have h1 := ih (by omega)
                have h2 := hchol_q.hlov (a + l + d) (by omega); simp only [gsSqS_zero] at h2
                calc gsSqQ B1 (a + l) (by omega) * Gc (a + l)
                    ≤ (136 / 100 : ℚ) ^ d * (gsSqQ B1 (a + l + d) (by omega) * Gc (a + l + d)) := h1
                  _ ≤ (136 / 100 : ℚ) ^ d * ((136 / 100 : ℚ) * gsSqQ B1 (a + l + d + 1) (by omega) * Gc (a + l + d + 1)) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
                  _ = (136 / 100 : ℚ) ^ (d + 1) * (gsSqQ B1 (a + l + (d + 1)) (by omega) * Gc (a + l + (d + 1))) := by
                      have hgs_eq : gsSqQ B1 (a + l + (d + 1)) (by omega) = gsSqQ B1 (a + l + d + 1) (by omega) := by congr 1
                      have hG_eq : Gc (a + l + (d + 1)) = Gc (a + l + d + 1) := by congr 1
                      rw [pow_succ, hgs_eq, hG_eq]; ring
            have h1 := htele (r - l) (by omega)
            have hidx : a + l + (r - l) = a + r := by omega
            have hGa_pos : 0 < G a := by linarith only [hchol0.hG_ge1 a]
            have hG_lo : G a ≤ Gc (a + l) := step0GEnv_ge_Ga hchol_q.hdet (by omega) hGa_pos.le (by omega)
            have hG_hi : Gc (a + r) ≤ (2 : ℚ) ^ 33 * G a := by
              rw [← step0GEnv_ge_end (by omega) (by omega : a + (q - 10) ≤ k) (B := B1) (G_orig := G)]
              exact hchol_q.hG_le (a + r) (by omega)
            have hpow : (136 / 100 : ℚ) ^ (r - l) ≤ (2 : ℚ) ^ 13 :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : r - l ≤ 28)).trans step0_siegel_pow_28_le
            have hmul : gsSqQ B1 (a + l) (by omega) * G a ≤ ((2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega)) * G a := by
              have h1' : gsSqQ B1 (a + l) (by omega) * Gc (a + l) ≤
                  (136 / 100 : ℚ) ^ (r - l) * (gsSqQ B1 (a + r) (by omega) * Gc (a + r)) := by simpa only [hidx] using h1
              calc gsSqQ B1 (a + l) (by omega) * G a
                  ≤ gsSqQ B1 (a + l) (by omega) * Gc (a + l) := mul_le_mul_of_nonneg_left hG_lo (bStar_props B1 hchol_q.hdet _ _).2.1.le
                _ ≤ (136 / 100 : ℚ) ^ (r - l) * (gsSqQ B1 (a + r) (by omega) * Gc (a + r)) := h1'
                _ ≤ (2 : ℚ) ^ 13 * (gsSqQ B1 (a + r) (by omega) * ((2 : ℚ) ^ 33 * G a)) :=
                    mul_le_mul hpow (mul_le_mul_of_nonneg_left hG_hi (bStar_props B1 hchol_q.hdet _ _).2.1.le)
                      (mul_nonneg (bStar_props B1 hchol_q.hdet _ _).2.1.le (by linarith only [hchol_q.hG_ge1 (a + r)])) (by positivity)
                _ = ((2 : ℚ) ^ 46 * gsSqQ B1 (a + r) (by omega)) * G a := by rw [show (2 : ℚ) ^ 46 = (2 : ℚ) ^ 13 * (2 : ℚ) ^ 33 by rw [← pow_add]]; ring
                _ ≤ ((2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega)) * G a :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (bStar_props B1 hchol_q.hdet _ _).2.1.le) hGa_pos.le
            exact le_of_mul_le_mul_right hmul hGa_pos
          have hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B1 (a + j) (by omega) := fun j hj => by
            have ha_ge : (1 : ℚ) / (2 : ℚ) ^ 60 ≤ gsSqQ B1 a (by omega) := by
              by_cases ha0 : a = 0
              · subst ha0; exact (by norm_num : (1 : ℚ) / (2 : ℚ) ^ 60 ≤ 1).trans (step0_gsSq_ge_one_zero hchol_q.hdet hk1)
              · exact (hL_lb (by omega)).trans (gsSqQ_ge_of_inBlockSpan hchol0.hdet hchol_q.hdet (by omega) haq hblk1 (hL_min (by omega)))
            have hr0 := hrat_all 0 j (Nat.zero_le j) hj
            have ha0_eq : gsSqQ B1 (a + 0) (by omega) = gsSqQ B1 a (by omega) := by congr 1
            rw [ha0_eq] at hr0
            rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 115)]
            have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ 60 * gsSqQ B1 a (by omega) := by
              rwa [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 60), mul_comm] at ha_ge
            calc (1 : ℚ) ≤ (2 : ℚ) ^ 60 * gsSqQ B1 a (by omega) := hge1
              _ ≤ (2 : ℚ) ^ 60 * ((2 : ℚ) ^ 50 * gsSqQ B1 (a + j) (by omega)) := mul_le_mul_of_nonneg_left hr0 (by positivity)
              _ = (2 : ℚ) ^ 110 * gsSqQ B1 (a + j) (by omega) := by rw [← mul_assoc, ← pow_add]
              _ ≤ (2 : ℚ) ^ 115 * gsSqQ B1 (a + j) (by omega) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (bStar_props B1 hchol_q.hdet _ _).2.1.le
              _ = gsSqQ B1 (a + j) (by omega) * (2 : ℚ) ^ 115 := mul_comm _ _
          have ⟨hRtop, hrat_last_1000⟩ := step0_rtop_core10_dual_wide hq17 hq28 haq hk65 hchol_q hGc80 hgs1 hgs_lb hlov10 hcore1
            (fun m hm1 hm2 => by
              have h1 := hpref1 (q - m) (by omega) (by omega)
              simpa only [show q - (q - m) = m by omega] using h1)
          have hrat_last : ∀ l (hl : l < q), gsSqQ B1 (a + l) (by omega) ≤
              (if q ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B1 (a + (q - 1)) (by omega) := fun l hl => by
            rw [ite_eq_right (by omega : ¬q ≤ 16)]; exact hrat_last_1000 l hl
          have hgs119 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 119 := fun l hl => by
            by_cases hin : a ≤ l ∧ l < a + q
            · have hlast1 : gsSqQ B1 (a + (q - 1)) (by omega) ≤ (2 : ℚ) ^ 107 := by
                have h := hgs_last0 B1 hchol_q.hdet hblk1
                have heq : gsSqQ B1 (a + q - 1) (by omega) = gsSqQ B1 (a + (q - 1)) (by omega) := by congr 1; omega
                rw [heq] at h; exact h.trans (pow_le_pow_right₀ (by norm_num) heLast0)
              have hrl := hrat_last_1000 (l - a) (by omega)
              have heq : gsSqQ B1 (a + (l - a)) (by omega) = gsSqQ B1 l hl := by congr 1; omega
              rw [heq] at hrl
              calc gsSqQ B1 l hl ≤ (1000 : ℚ) * gsSqQ B1 (a + (q - 1)) (by omega) := hrl
                _ ≤ (2 : ℚ) ^ 10 * (2 : ℚ) ^ 107 := mul_le_mul (by norm_num) hlast1 (bStar_props B1 hchol_q.hdet _ _).2.1.le (by positivity)
                _ = (2 : ℚ) ^ 117 := by rw [← pow_add]
                _ ≤ (2 : ℚ) ^ 119 := pow_le_pow_right₀ (by norm_num) (by decide)
            · rw [step0_gsSq_eq_outside_block hchol0.hdet hchol_q.hdet hblk1 haq hl (by omega)]
              exact (hgs_out0 l hl (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast0 + 12 ≤ 119))
          have hrm62 : ∀ r (hr : r < q), ∀ c : Fin k, (B1 ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ 62 := fun r hr c => by
            have hrow_r := step0_rowSq_le_of_gsSq hchol_q.hdet hk65 haq (fun l hl => hgs119 l (by omega))
              (fun i hi j hj => hchol_q.hmu i j hi hj) (a + r) (by omega)
            exact step0_rowMax_le_of_rowSq (by omega)
              (hrow_r.trans (pow_le_pow_right₀ (by norm_num) (by decide : 119 + 5 ≤ 2 * 62))) c
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
            step0_dualSvpRaw_tight hU.hM.hDualRaw hU.hM.hS (by have := hU.hM.hbDualRaw; omega) mem hk1 hk65
              haq hq2 hq28 (by decide : 62 ≤ 156) hchol_q hGc80 hgs1 hgs_lb hrat_last hrat_all hrm62
              (fun r hr => step0_aBound28_lt_10100 r (by omega)) hRtop
              hH_pos (hex_short B1 hchol_q.hdet)
              (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
          have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
          have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
            rw [hz, abs_zero] at hdet_sf_abs; exact hchol_q.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
          have hrm_sf80 : ∀ t' (ht' : t' < q), ∀ c : Fin k, (Bf ⟨a + t', by omega⟩ c).natAbs ≤ 2 ^ 80 := fun t' ht' c => by
            have h1 := hrm_sf t' ht' c; rw [ite_eq_right (by omega : ¬q ≤ 16)] at h1; exact h1
          obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
            step0_raw_post_inv_bounds hk65 haq le_rfl le_rfl (by decide : 80 ≤ 103)
              hchol_q.hdet hdet_sf_abs hblk1 hblk_s hrm_sf80 hrow1 hB156_1 hgs1
          have hdmu_s : DMUPrefixEq sb a s1 sf :=
            dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 haq hmf
          have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol_a1 hdet_fnz
              (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
          have hbstep0 := step0_blockStep_congr_left hchol0.hdet hchol_q.hdet (by omega) haq hblk1
            (Or.inr le_rfl) haq (Or.inl le_rfl) (by omega) hbstep
          refine ⟨sf, rf.mono (step0_cy28Dual_le hk65 hq17 hq28) (step0_cy28Dual_le hk65 hq17 hq28),
            hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
              (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
            hcsf, ?_⟩
          dsimp only [Qfinal]; rw [hBf_eq]
          exact ⟨hblk_f, hdet_sf_abs.trans hdet1, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hbstep0,
            dmuPrefixEq_trans hdmu1 hdmu_s⟩ }
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf⟩ :=
    fpS8Dual28_spec hslice hU hmy mem hq2 hq28 (by omega : a + q ≤ 65) hret C
      (fun s1 hme => uvec16Inv_of_stk_memExcept mem.hsb_lt hk65 (le_rfl : 504 ≤ 504) hme hI0)
      hpc hra hx10 hx11 hx12 hx13
  exact ⟨sf, stateToMat sb k B_init sf, rf, hpcf, hmf, hcsf, hQf⟩

end Submission.Tower
