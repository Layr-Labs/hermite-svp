import Submission.Tower.FullStep0S8Bridge

/-!
# Complete Verified `fpS8Primal28Code` (`2 ≤ q ≤ 28`, `FullStep0S8Primal`)

Exports **`step0_s8Primal28_spec`**: wide-gap verified specification of `fpS8Primal28Code` covering
BOTH fast path (`2 ≤ q ≤ 16`) AND Core-10 Suffix-Freezing (`17 ≤ q ≤ 28`, `eLast0 ≤ 107`,
`G k ≤ 2^40`, `L_lo_sq ≥ 2^{-48}`), parameterized over `(H, hex_short)` for Cohn–Elkies `q = 28`
and Blichfeldt `2 ≤ q ≤ 28`.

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

private theorem s8b_pow_4008_6_le_8 : (4008 / 2998 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 3 := by
  have hnat : 4008 ^ 6 ≤ 8 * 2998 ^ 6 := by decide
  have hq : (4008 : ℚ) ^ 6 ≤ (2 : ℚ) ^ 3 * (2998 : ℚ) ^ 6 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity)]; exact hq

private theorem s8b_siegel_9_le_16 : (136 / 100 : ℚ) ^ 9 ≤ (2 : ℚ) ^ 4 := by
  have hnat : 136 ^ 9 ≤ 16 * 100 ^ 9 := by decide
  have hq : (136 : ℚ) ^ 9 ≤ (2 : ℚ) ^ 4 * (100 : ℚ) ^ 9 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity)]; exact hq


/-- **Complete Verified Specification of `fpS8Primal28Code` (`2 ≤ q ≤ 28`):**
Handles BOTH `2 ≤ q ≤ 16` (fast path, `cy = 10^18 + CY_U16_PRIM + 50`) AND `17 ≤ q ≤ 28`
(Core-10 Suffix-Freezing, `cy = CY_S8_28_TIGHT`) for ANY `eLast0 ≤ 107`, `G k ≤ 2^40`, `L_lo_sq ≥ 2^{-48}`! -/
theorem step0_s8Primal28_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k a q eLast0 ret : Nat} {U : S8TopBases} {s0 : State}
    {B_init : Fin k → Fin k → Int} {L_lo_sq : ℚ} {G : Nat → ℚ} {H : ℝ}
    (hslice : SliceAt image myBase (fpS8Primal28Code myBase U))
    (hU : U.SlicesOk image) (hmy : myBase + 92 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k)
    (heLast0 : eLast0 ≤ 107)
    (hGk_le : G k ≤ (2 : ℚ) ^ 40) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + q) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 63 ≤ L_lo_sq)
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
      ∃ y : Nat → Int, (∃ t < q, y t ≠ 0) ∧
        (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a ∧
        (fpProjQForm B a q haq y : ℝ) ≤ H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol B) (a + j)) ^ ((1 : ℝ) / (q : ℝ)))
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q) :
    let cyOut := if q ≤ 16 then 10 ^ 18 + CY_U16_PRIM + 50 else CY_S8_28_TIGHT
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
      BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) (q - 1) a (a + 1) a (a + q)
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
    BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) (q - 1) a (a + 1) a (a + q)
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
  have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 40 ≤ 80))
  have hL_lb87 : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq := fun ha =>
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 63 ≤ 102))).trans (hL_lb ha)
  have hI0 : P0 s0 := by
    have hB_eq : stateToMat sb k B_init s0 = B_init := funext fun r => funext fun c => by
      dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hB_mem0 r.val r.isLt c.val c.isLt
    dsimp only [P0, uvec16Inv]; rw [hB_eq]
    exact ⟨step0_sameRowBlock_refl B_init, rfl, hB_mem0, hgs0, hrow0, hB156_0, hchol0, hUany_ok B_init, dmuPrefixEq_refl sb a s0⟩
  -- Build S8PrimalContract covering both fast (q ≤ 16) and core (17 ≤ q ≤ 28)
  let C : S8PrimalContract regions image U sb k a q cyOut P0 Qfinal :=
    { hP0_mem := fun _ _ hmem hP => uvec16Inv_mem hmem hP
      hQ_mem := hQfinal_mem
      fast := fun hq16 => by
        obtain ⟨Q1, hc1, hc2⟩ := step0_s8_fast_primal (s_ref := s0) hU mem hk1 hk65 hq2 hq16 haq
          (by omega : eLast0 ≤ 155) hG73 hG_const hL_min hL_gap hL_lb87 hgs_last0 hgs_out0 hH_pos hex_short
        refine ⟨Q1, 10 ^ 18, CY_U16_PRIM, by dsimp only [cyOut]; rw [ite_eq_left hq16], hc1,
          ⟨hQfinal_mem, fun s1 rt hrt hpc1 hra1 hargs hQ1 => ?_⟩⟩
        obtain ⟨sf, rf, hpcf, hmf, hcsf, h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := hc2.run s1 rt hrt hpc1 hra1 hargs hQ1
        exact ⟨sf, rf, hpcf, hmf, hcsf, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      core := fun hq17 => by
        -- Core-10 Suffix-Freezing invariant Inv m s (10 ≤ m ≤ q)
        let Inv : Nat → State → Prop := fun m s =>
          let B := stateToMat sb k B_init s
          SameRowBlock a q B_init B ∧
          |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
          (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
          (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
          (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
          -- (1) Core-10 suffix geometric-mean bounds for l ∈ (max m 10, q]
          (∀ l, max m 10 < l → l ≤ q →
            (∏ i ∈ Finset.range l, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (l : ℝ)) ≤
              ((hmCeil100k l : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (l - 1))) ∧
          -- (2) Loop-1 0.99-LLL witnesses for l ∈ (max m 16, q]
          (∀ l (_ : max m 16 < l) (_ : l ≤ q), ∃ B_lll : Fin k → Fin k → Int,
            (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a l B_lll B ∧
            (∀ r (hr : r + 1 < l), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
            gsSqQ B (a + l - 1) (by omega) = gsSqQ B_lll (a + l - 1) (by omega)) ∧
          -- (3) Loop-2 codim-1 dual interlacing for l ∈ (m, min 16 q]
          (∀ l (_ : m < l) (_ : l ≤ 16), ∀ B' : Fin k → Fin k → Int,
            (Matrix.of B').det ≠ 0 → SameRowBlock a (l - 1) B B' →
            gsSqQ B' (a + l - 2) (by omega) ≤ (4008 / 2998 : ℚ) * gsSqQ B (a + l - 1) (by omega)) ∧
          DMUPrefixEq sb a s0 s
        have hInv_mem : ∀ m s1 s2, s1.mem = s2.mem → Inv m s1 → Inv m s2 := fun m s1 s2 hmem hI => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
            funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
            funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hI
          dsimp only [Inv]; rw [hB, hM', hD']
          exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
            h4, h5, h6, h7, h8, h9, h10, dmuPrefixEq_of_mem hmem h11⟩
        -- Key helper: from Inv m s, EVERY B' in SameRowBlock a m B B' has gsSqQ B' (a + m - 1) ≤ 2^145
        -- and EVERY frozen r ∈ [m, q) has gsSqQ B (a + r) ≤ 2^145!
        have hbound_frozen : ∀ m (_ : 10 ≤ m) (_ : m ≤ q), ∀ s, Inv m s →
            let B := stateToMat sb k B_init s
            (∀ B' : Fin k → Fin k → Int, (Matrix.of B').det ≠ 0 → SameRowBlock a m B B' →
              gsSqQ B' (a + m - 1) (by omega) ≤ (2 : ℚ) ^ 145) ∧
            (∀ r (hr : m ≤ r) (hrq : r < q), gsSqQ B (a + r) (by omega) ≤ (2 : ℚ) ^ 145) := by
          intro m hm10 hmq s hI
          obtain ⟨hblk, _, _, _, _, _, hchol, _, hwit, hinter, _⟩ := hI
          set B := stateToMat sb k B_init s
          have hgs_ge16 : ∀ m' (_ : max m 16 ≤ m') (_ : m' ≤ q), ∀ B' : Fin k → Fin k → Int,
              (Matrix.of B').det ≠ 0 → SameRowBlock a m' B B' →
              gsSqQ B' (a + m' - 1) (by omega) ≤ (2 : ℚ) ^ 142 := fun m' hm'1 hm'q B' hdet' hblk' => by
            have hblk_all : SameRowBlock a q B_init B' :=
              step0_sameRowBlock_trans hblk (step0_sameRowBlock_of_sub le_rfl (by omega) hblk')
            by_cases hmq' : m' = q
            · subst hmq'; exact (hgs_last0 B' hdet' hblk_all).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast0 ≤ 142))
            · have htel := step0_wedge_telescope_dual (k := k) (a := a) (q := q) (m := m') hdet' haq hq28 (by omega) (by omega)
                (fun l hl1 hl2 => by
                  obtain ⟨Bl, hdetl, hblkl, hlovl, heql⟩ := hwit l (by omega) hl2
                  have hblkl' : SameRowBlock a l Bl B' :=
                    step0_sameRowBlock_trans hblkl (step0_sameRowBlock_of_sub le_rfl (by omega) hblk')
                  have heql' : gsSqQ B' (a + l - 1) (by omega) = gsSqQ Bl (a + l - 1) (by omega) :=
                    (step0_gsSq_eq_outside_block hchol.hdet hdet' hblk' (by omega) (by omega) (Or.inr (by omega))).trans heql
                  exact ⟨Bl, hdetl, hblkl', hlovl, heql'⟩)
              have hlast := hgs_last0 B' hdet' hblk_all
              calc gsSqQ B' (a + m' - 1) (by omega) ≤ (2 : ℚ) ^ 35 * gsSqQ B' (a + q - 1) (by omega) := htel
                _ ≤ (2 : ℚ) ^ 35 * (2 : ℚ) ^ eLast0 := mul_le_mul_of_nonneg_left hlast (by positivity)
                _ = (2 : ℚ) ^ (35 + eLast0) := by rw [← pow_add]
                _ ≤ (2 : ℚ) ^ 142 := pow_le_pow_right₀ (by norm_num) (by omega)
          have hgs_any : ∀ m' (_ : m ≤ m') (_ : m' ≤ q), ∀ B' : Fin k → Fin k → Int,
              (Matrix.of B').det ≠ 0 → SameRowBlock a m' B B' →
              gsSqQ B' (a + m' - 1) (by omega) ≤
                (if 16 ≤ m' then 1 else (4008 / 2998 : ℚ) ^ (16 - m')) * (2 : ℚ) ^ 142 := by
            intro m'
            -- Induct downward on 16 - m'
            have hind : ∀ d m' (_ : 16 - m' = d) (_ : m ≤ m') (_ : m' ≤ q), ∀ B' : Fin k → Fin k → Int,
                (Matrix.of B').det ≠ 0 → SameRowBlock a m' B B' →
                gsSqQ B' (a + m' - 1) (by omega) ≤
                  (if 16 ≤ m' then 1 else (4008 / 2998 : ℚ) ^ (16 - m')) * (2 : ℚ) ^ 142 := by
              intro d; induction d with
              | zero =>
                intro m' hd hm'1 hm'q B' hdet' hblk'
                have h16 : 16 ≤ m' := by omega
                rw [ite_eq_left h16, one_mul]; exact hgs_ge16 m' (by omega) hm'q B' hdet' hblk'
              | succ d ih =>
                intro m' hd hm'1 hm'q B' hdet' hblk'
                have hlt16 : ¬(16 ≤ m') := by omega
                rw [ite_eq_right hlt16]
                have hstep := hinter (m' + 1) (by omega) (by omega) B' hdet' (by simpa only [Nat.add_sub_cancel] using hblk')
                have hprev := ih (m' + 1) (by omega) (by omega) (by omega) B hchol.hdet (step0_sameRowBlock_refl B)
                have hpow_le : (4008 / 2998 : ℚ) * ((if 16 ≤ m' + 1 then 1 else (4008 / 2998 : ℚ) ^ (16 - (m' + 1))) * (2 : ℚ) ^ 142) =
                    (4008 / 2998 : ℚ) ^ (16 - m') * (2 : ℚ) ^ 142 := by
                  split_ifs with h16'
                  · have : 16 - m' = 1 := by omega
                    rw [this, pow_one, one_mul]
                  · rw [show 16 - m' = (16 - (m' + 1)) + 1 by omega, pow_succ']; ring
                have hidx : gsSqQ B' (a + (m' + 1) - 2) (by omega) = gsSqQ B' (a + m' - 1) (by omega) := by congr 1
                rw [hidx] at hstep
                calc gsSqQ B' (a + m' - 1) (by omega)
                    ≤ (4008 / 2998 : ℚ) * gsSqQ B (a + (m' + 1) - 1) (by omega) := hstep
                  _ ≤ (4008 / 2998 : ℚ) * ((if 16 ≤ m' + 1 then 1 else (4008 / 2998 : ℚ) ^ (16 - (m' + 1))) * (2 : ℚ) ^ 142) :=
                      mul_le_mul_of_nonneg_left hprev (by norm_num)
                  _ = (4008 / 2998 : ℚ) ^ (16 - m') * (2 : ℚ) ^ 142 := hpow_le
            intro hm'1 hm'q B' hdet' hblk'
            exact hind (16 - m') m' rfl hm'1 hm'q B' hdet' hblk'
          have hfac_le : ∀ m', 10 ≤ m' → (if 16 ≤ m' then (1 : ℚ) else (4008 / 2998 : ℚ) ^ (16 - m')) ≤ (2 : ℚ) ^ 3 := fun m' hm'10 => by
            split_ifs
            · norm_num
            · exact (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4008 / 2998) (by omega : 16 - m' ≤ 6)).trans s8b_pow_4008_6_le_8
          refine ⟨fun B' hdet' hblk' => ?_, fun r hr hrq => ?_⟩
          · calc gsSqQ B' (a + m - 1) (by omega)
                ≤ (if 16 ≤ m then 1 else (4008 / 2998 : ℚ) ^ (16 - m)) * (2 : ℚ) ^ 142 := hgs_any m le_rfl hmq B' hdet' hblk'
              _ ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 142 := mul_le_mul_of_nonneg_right (hfac_le m hm10) (by positivity)
              _ = (2 : ℚ) ^ 145 := by rw [← pow_add]
          · have h1 := hgs_any (r + 1) (by omega) (by omega) B hchol.hdet (step0_sameRowBlock_refl B)
            have heq : gsSqQ B (a + (r + 1) - 1) (by omega) = gsSqQ B (a + r) (by omega) := by congr 1
            rw [heq] at h1
            calc gsSqQ B (a + r) (by omega)
                ≤ (if 16 ≤ r + 1 then 1 else (4008 / 2998 : ℚ) ^ (16 - (r + 1))) * (2 : ℚ) ^ 142 := h1
              _ ≤ (2 : ℚ) ^ 3 * (2 : ℚ) ^ 142 := mul_le_mul_of_nonneg_right (hfac_le (r + 1) (by omega)) (by positivity)
              _ = (2 : ℚ) ^ 145 := by rw [← pow_add]
        -- Helper: Inv m s satisfies hL_min / hL_gap / hgs_out for block [a, a + m) (eLast = 145)
        have hInv_sub_pre : ∀ m, 10 ≤ m → m ≤ q → ∀ s, Inv m s →
            let B := stateToMat sb k B_init s
            (0 < a → ∀ v, InBlockSpan B a (a + m) v → L_lo_sq ≤ gsSqProjQ B a (by omega) v) ∧
            (0 < a → gsSqQ B (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a) ∧
            (∀ l (hl : l < k), (l < a ∨ a + m ≤ l) → gsSqQ B l hl ≤ (2 : ℚ) ^ (145 + 12)) := by
          intro m hm10 hmq s hI
          have hfr := (hbound_frozen m hm10 hmq s hI).2
          obtain ⟨hblk, _, _, _, _, _, hchol, _, _, _, _⟩ := hI
          set B := stateToMat sb k B_init s
          refine ⟨fun ha v hv => ?_, fun ha => ?_, fun l hl hout => ?_⟩
          · rw [gsSqProjQ_eq_of_prefix (B1 := B_init) (by omega) fun i hi hia => hblk.fixLeft ⟨i, hi⟩ hia]
            exact hL_min ha v (inBlockSpan_of_sameRowBlock hchol0.hdet hchol.hdet haq (by omega) hblk hv)
          · rw [step0_gsSq_congr_prefix hchol0.hdet hchol.hdet (by omega) fun i hi hia => hblk.fixLeft ⟨i, hi⟩ (by dsimp only; omega)]
            exact hL_gap ha
          · by_cases hin : a ≤ l ∧ l < a + q
            · have h1 := hfr (l - a) (by omega) (by omega)
              have heq : gsSqQ B (a + (l - a)) (by omega) = gsSqQ B l hl := by congr 1; omega
              rw [heq] at h1; exact h1.trans (pow_le_pow_right₀ (by norm_num) (by decide : 145 ≤ 145 + 12))
            · rw [step0_gsSq_eq_outside_block hchol0.hdet hchol.hdet hblk haq hl (by omega)]
              exact (hgs_out0 l hl (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast0 + 12 ≤ 145 + 12))
        -- Define Q1, Q2, Q3, Q4 for Core-10 + SizeRed + Final Primal
        let Q1 : State → Prop := fun s =>
          Inv 10 s ∧
          let B := stateToMat sb k B_init s
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) (a + 10) 384 0 (136 / 100) G ∧
          (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ (145 + 12)) ∧
          (∀ r (hr : r < 10), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega)) ∧
          (∀ r (hr : r + 1 < 10), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) ∧
          (∀ r (hr : r < 10), ∀ c : Fin k, (B ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ ((145 + 18) / 2))
        let Q2 : State → Prop := fun s =>
          Inv 10 s ∧
          let B := stateToMat sb k B_init s
          gsSq (rowToCol B) a ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 *
            (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / 10)
        let Q3 : State → Prop := fun s =>
          Q2 s ∧
          let B := stateToMat sb k B_init s
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) (a + 10) 384 0 (136 / 100) G ∧
          (∀ r (hr : r + 1 < 10), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega))
        let Q4 : State → Prop := fun s =>
          let B := stateToMat sb k B_init s
          SameRowBlock a q B_init B ∧
          |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
          (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
          (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
          (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
          (∀ l, 10 < l → l ≤ q →
            (∏ i ∈ Finset.range l, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (l : ℝ)) ≤
              ((hmCeil100k l : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (l - 1))) ∧
          DMUPrefixEq sb a s0 s ∧
          gsSq (rowToCol B) a ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 *
            (∏ i ∈ Finset.range 10, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / 10) ∧
          (∀ r (hr : r + 1 < 10), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) ∧
          (∀ r (hr : 9 ≤ r) (hrq : r < q), gsSqQ B (a + r) (by omega) ≤ (2 : ℚ) ^ 145) ∧
          FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) (a + q) 384 0 (136 / 100) (step0GEnv B a q haq G)
        have hQ1_mem : ∀ s1 s2, s1.mem = s2.mem → Q1 s1 → Q1 s2 := fun s1 s2 hmem ⟨hI, h1, h2, h3, h4, h5⟩ => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
            funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
            funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          refine ⟨hInv_mem 10 s1 s2 hmem hI, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hB, hM', hD']; exact h1
          · rwa [hB]
          · rwa [hB]
          · rwa [hB]
          · rwa [hB]
        have hQ2_mem : ∀ s1 s2, s1.mem = s2.mem → Q2 s1 → Q2 s2 := fun s1 s2 hmem ⟨hI, h1⟩ => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          exact ⟨hInv_mem 10 s1 s2 hmem hI, by rw [hB]; exact h1⟩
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
        have hQ4_mem : ∀ s1 s2, s1.mem = s2.mem → Q4 s1 → Q4 s2 := fun s1 s2 hmem hQ => by
          have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; split_ifs
            · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            · rfl
          have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
            funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
            funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hQ
          dsimp only [Q4]; rw [hB, hM', hD']
          exact ⟨h1, h2, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc),
            h4, h5, h6, h7, h8, dmuPrefixEq_of_mem hmem h9, h10, h11, h12, h13⟩
        -- Helper: Lift Inv m preservation across any SameRowBlock a m B B'
        have hInv_pres_tail : ∀ m, 10 ≤ m → m ≤ q → ∀ B B' : Fin k → Fin k → Int,
            (Matrix.of B).det ≠ 0 → (Matrix.of B').det ≠ 0 → SameRowBlock a m B B' →
            (∀ l, max m 10 < l → l ≤ q →
              (∏ i ∈ Finset.range l, gsSq (rowToCol B) (a + i)) ^ ((1 : ℝ) / (l : ℝ)) ≤
                ((hmCeil100k l : ℝ) / 100000) ^ 2 * gsSq (rowToCol B) (a + (l - 1))) →
            (∀ l (_ : max m 16 < l) (_ : l ≤ q), ∃ B_lll : Fin k → Fin k → Int,
              (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a l B_lll B ∧
              (∀ r (hr : r + 1 < l), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
              gsSqQ B (a + l - 1) (by omega) = gsSqQ B_lll (a + l - 1) (by omega)) →
            (∀ l (_ : m < l) (_ : l ≤ 16), ∀ B'' : Fin k → Fin k → Int,
              (Matrix.of B'').det ≠ 0 → SameRowBlock a (l - 1) B B'' →
              gsSqQ B'' (a + l - 2) (by omega) ≤ (4008 / 2998 : ℚ) * gsSqQ B (a + l - 1) (by omega)) →
            (∀ l, max m 10 < l → l ≤ q →
              (∏ i ∈ Finset.range l, gsSq (rowToCol B') (a + i)) ^ ((1 : ℝ) / (l : ℝ)) ≤
                ((hmCeil100k l : ℝ) / 100000) ^ 2 * gsSq (rowToCol B') (a + (l - 1))) ∧
            (∀ l (_ : max m 16 < l) (_ : l ≤ q), ∃ B_lll : Fin k → Fin k → Int,
              (Matrix.of B_lll).det ≠ 0 ∧ SameRowBlock a l B_lll B' ∧
              (∀ r (hr : r + 1 < l), gsSqQ B_lll (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_lll (a + r + 1) (by omega)) ∧
              gsSqQ B' (a + l - 1) (by omega) = gsSqQ B_lll (a + l - 1) (by omega)) ∧
            (∀ l (_ : m < l) (_ : l ≤ 16), ∀ B'' : Fin k → Fin k → Int,
              (Matrix.of B'').det ≠ 0 → SameRowBlock a (l - 1) B' B'' →
              gsSqQ B'' (a + l - 2) (by omega) ≤ (4008 / 2998 : ℚ) * gsSqQ B' (a + l - 1) (by omega)) := by
          intro m hm10 hmq B B' hdetB hdetB' hblk' hsuff hwit hinter
          refine ⟨fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_, fun l hl1 hl2 B'' hdet'' hblk'' => ?_⟩
          · have hsub : SameRowBlock a l B B' := step0_sameRowBlock_of_sub le_rfl (by omega) hblk'
            rw [step0_gsSq_prod_congr_block hdetB hdetB' hsub (by omega),
                gsSq_rowToCol_eq_gsSqQ B' hdetB' (by omega),
                step0_gsSq_eq_outside_block hdetB hdetB' hblk' (by omega) (by omega) (Or.inr (by omega)),
                ← gsSq_rowToCol_eq_gsSqQ B hdetB (by omega)]
            exact hsuff l hl1 hl2
          · obtain ⟨Bl, hdetl, hblkl, hlovl, heql⟩ := hwit l hl1 hl2
            exact ⟨Bl, hdetl, step0_sameRowBlock_trans hblkl (step0_sameRowBlock_of_sub le_rfl (by omega) hblk'), hlovl,
              (step0_gsSq_eq_outside_block hdetB hdetB' hblk' (by omega) (by omega) (Or.inr (by omega))).trans heql⟩
          · rw [step0_gsSq_eq_outside_block hdetB hdetB' hblk' (by omega) (by omega) (Or.inr (by omega))]
            exact hinter l hl1 hl2 B'' hdet'' (step0_sameRowBlock_trans (step0_sameRowBlock_of_sub le_rfl (by omega) hblk') hblk'')
        refine ⟨Inv, Q1, Q2, Q3, Q4, CY_UVEC16 + 12, 10 ^ 18 + CY_U16_DUAL + 20, 10 ^ 18, CY_U16_PRIM,
          10 ^ 18, 10 ^ 18, 102006 * 10 ^ 18, ?_, hInv_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        -- Cycle budget
        · dsimp only [cyOut]; rw [ite_eq_right (by omega : ¬q ≤ 16)]
          exact step0_s8Primal28_cy_le hq17 hq28
        -- P0 → Inv q
        · intro s ⟨hblk, hdet, hBm, hgs, hrow, hB156, hchol, _, hdmu⟩
          exact ⟨hblk, hdet, hBm, hgs, hrow, hB156, hchol,
            fun l h1 h2 => by omega, fun l h1 h2 => by omega, fun l h1 h2 => by omega, hdmu⟩
        -- Loop 1: 17 ≤ m ≤ q, fpUVec16Dual(a, m)
        · intro m hm17 hmq
          refine ⟨CY_UVEC16, le_rfl, ⟨hInv_mem (m - 1), fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hI => ?_⟩⟩
          have hgl := (hbound_frozen m (by omega) hmq s1 hI).1
          obtain ⟨hLm, hLg, hgo⟩ := hInv_sub_pre m (by omega) hmq s1 hI
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol1, hsuff1, hwit1, hinter1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, hdet_s, hBm_f, hgs_f, hrow_f, hB156_f, hlov_f, hchol_f, hbound_f, hdmu_s⟩ :=
            step0_uvec16Dual_tight hU.hUVec16D hU.hM hU.hbUVec16D mem hk1 hk65 hm17 (by omega) (by omega)
              (by decide : 145 ≤ 155) hG73 hG_const hLm hLg hL_lb87 hgl hgo hBm1 hgs1 hrow1 hB156_1 hchol1
              hrt hpc1 hra1 hx10' hx11' hx12' hx13'
          have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_f r.val r.isLt c.val c.isLt
          have hchol_a : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            { hi := by omega, hdet := hchol_f.hdet, halpha_ge := hchol_f.halpha_ge, halpha_le := hchol_f.halpha_le,
              hG_ge1 := hchol_f.hG_ge1, hG_le := hchol_f.hG_le, hG_big := hchol_f.hG_big,
              hlow0 := fun ha => hchol_f.hlow0 (by omega), hD0_exact := fun ha => hchol_f.hD0_exact (by omega),
              hmu := fun i j hi hj => hchol_f.hmu i j (by omega) hj,
              hlov := fun i hi => hchol_f.hlov i (by omega),
              hD_err := fun i hi => hchol_f.hD_err i (by omega),
              hMU_err := fun i j hi hj => hchol_f.hMU_err i j (by omega) hj,
              hMU0_err := fun i hi hi0 => hchol_f.hMU0_err i (by omega) hi0 }
          obtain ⟨hsuff_old, hwit_old, hinter_old⟩ :=
            hInv_pres_tail m (by omega) hmq B1 Bf hchol1.hdet hchol_f.hdet hblk_s hsuff1 hwit1 hinter1
          refine ⟨sf, rf, hpcf, fun ad had hn => hmf.rdW_eq had (fun hm' => hn (step0_s8WorkMod_mono (by decide : 440 ≤ 448) hm')),
            hcsf, ?_⟩
          dsimp only [Inv]; rw [hBf_eq]
          refine ⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub le_rfl (by omega) hblk_s),
            hdet_s.trans hdet1, hBm_f,
            fun l hl => (hgs_f l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 145 + 12 ≤ 213)),
            hrow_f, hB156_f, hchol_a, fun l hl1 hl2 => ?_, fun l hl1 hl2 => ?_, fun l hl1 hl2 => by omega,
            dmuPrefixEq_trans hdmu1 hdmu_s⟩
          · by_cases hlm : l = m
            · subst hlm; exact hbound_f
            · exact hsuff_old l (by omega) hl2
          · by_cases hlm : l = m
            · subst hlm; exact ⟨Bf, hchol_f.hdet, step0_sameRowBlock_refl Bf, hlov_f, rfl⟩
            · exact hwit_old l (by omega) hl2
        -- Loop 2: 11 ≤ m ≤ 16, LLL(a, a+m) + DualRaw(a, m)
        · intro m hm11 hm16
          let Qm : State → Prop := fun s =>
            Inv m s ∧
            let B := stateToMat sb k B_init s
            FPCholeskyInvTight B (fun i j => getS s (muTriAddr sb i j) 7)
              (fun i => getS s (dEntryAddr sb i) 14) (a + m) 384 0 (136 / 100) G ∧
            (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ (145 + 12)) ∧
            (∀ r (hr : r < m), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B (a + r) (by omega)) ∧
            (∀ r (hr : r + 1 < m), gsSqQ B (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (a + r + 1) (by omega)) ∧
            (∀ r (hr : r < m), ∀ c : Fin k, (B ⟨a + r, by omega⟩ c).natAbs ≤ 2 ^ ((145 + 18) / 2))
          have hQm_mem : ∀ s1 s2, s1.mem = s2.mem → Qm s1 → Qm s2 := fun s1 s2 hmem ⟨hI, h1, h2, h3, h4, h5⟩ => by
            have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
              dsimp only [stateToMat]; split_ifs
              · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
              · rfl
            have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
              funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
              funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            exact ⟨hInv_mem m s1 s2 hmem hI, by rw [hB, hM', hD']; exact h1, by rwa [hB], by rwa [hB], by rwa [hB], by rwa [hB]⟩
          refine ⟨Qm, 10 ^ 18, CY_U16_DUAL, le_rfl,
            ⟨hQm_mem, fun s1 rt hrt hpc1 hra1 hargs hI => ?_⟩,
            ⟨hInv_mem (m - 1), fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQm => ?_⟩⟩
          · -- LLL(a, a+m)
            have hgl := (hbound_frozen m (by omega) (by omega) s1 hI).1
            obtain ⟨hLm, hLg, hgo⟩ := hInv_sub_pre m (by omega) (by omega) s1 hI
            obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol1, hsuff1, hwit1, hinter1, hdmu1⟩ := hI
            set B1 := stateToMat sb k B_init s1
            let Um : List (Option Nat) := List.replicate (m + 1) none
            have hUm_ok : UVecOptValid m (subHalfDev B1 a m) Um :=
              ⟨by dsimp only [Um]; exact List.length_replicate, fun r hr v hv => by
                have : getOpt Um r = none := by unfold getOpt Um; rw [List.getElem?_replicate, ite_eq_left (by omega)]
                rw [this] at hv; cases hv⟩
            have hIu : uvec16Inv sb k a m (by omega) B1 G Um false s0 s1 := by
              have hBeq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
                dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm1 r.val r.isLt c.val c.isLt
              dsimp only [uvec16Inv]; rw [hBeq]
              exact ⟨step0_sameRowBlock_refl B1, rfl, hBm1, hgs1, hrow1, hB156_1, hchol1, hUm_ok, hdmu1⟩
            obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf⟩ :=
              (step0_uvec16_lll_step hU.hM mem hk1 hk65 (by omega : 1 ≤ m) (by omega : m ≤ 28) (by omega : a + m ≤ k)
                (by decide : 145 ≤ 155) hG73 hG_const hLm hLg hL_lb87 hgl hgo (U := Um) (isRev := false) (s_ref := s0) (by decide : 72 ≤ 448)).run
                s1 rt hrt hpc1 hra1 hargs hIu
            obtain ⟨⟨hblk_s, hdet_s, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_a, _, hdmu_f⟩, hchol_f, hgs_f, hlb_f, hlov_f, hrm_f, _⟩ := hQf
            have hBf_eq : stateToMat sb k B_init sf = stateToMat sb k B1 sf := funext fun r => funext fun c => by
              dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
            obtain ⟨hsuff', hwit', hinter'⟩ :=
              hInv_pres_tail m (by omega) (by omega) B1 (stateToMat sb k B1 sf) hchol1.hdet hchol_f.hdet hblk_s hsuff1 hwit1 hinter1
            refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
            dsimp only [Qm, Inv]; rw [hBf_eq]
            exact ⟨⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub le_rfl (by omega) hblk_s),
              hdet_s.trans hdet1, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_a, hsuff', hwit', hinter', hdmu_f⟩,
              hchol_f, hgs_f, hlb_f, hlov_f, hrm_f⟩
          · -- DualRaw(a, m)
            obtain ⟨⟨hblk1, hdet1, hBm1, _, hrow1, hB156_1, hchol1_a, hsuff1, hwit1, hinter1, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1⟩ := hQm
            set B1 := stateToMat sb k B_init s1
            have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
              (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 145 + 12 ≤ 213))
            have hrat_last : ∀ l (hl : l < m), gsSqQ B1 (a + l) (by omega) ≤
                (if m ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B1 (a + (m - 1)) (by omega) := fun l hl => by
              rw [ite_eq_left hm16]
              have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + m) (by omega) (fun i hi hai => by
                have := hlov1 (i - a) (by omega)
                simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
                (u := a + l) (v := a + (m - 1)) (by omega) (by omega) (by omega)
              exact hs.trans (mul_le_mul_of_nonneg_right
                ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + (m - 1) - (a + l) ≤ 15)).trans step0_siegel_pow_15_le)
                (bStar_props B1 hchol1.hdet (a + (m - 1)) (by omega)).2.1.le)
            have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < m), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
              have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + m) (by omega) (fun i hi hai => by
                have := hlov1 (i - a) (by omega)
                simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
                (u := a + l) (v := a + r) (by omega) (by omega) (by omega)
              exact hs.trans (mul_le_mul_of_nonneg_right
                ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - (a + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
                (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
            obtain ⟨z_ex, hz_nz, hz_le⟩ := exists_short_dual_blichfeldt (R := B1) (a := a) (q := m) (by omega) (by omega) hchol1.hdet
            let Hm : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ)))
            have hHm_pos : 0 < Hm := Real.sqrt_pos.mpr (by
              have hg : 0 < Real.Gamma ((m : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
              have hpi : 0 < Real.pi := Real.pi_pos; positivity)
            have hHm_sq : Hm ^ 2 = (2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ)) :=
              Real.sq_sqrt (by have hg : 0 < Real.Gamma ((m : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by positivity)
                               have hpi : 0 < Real.pi := Real.pi_pos; positivity)
            obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, hmin_dual⟩ :=
              step0_dualSvpRaw_tight hU.hM.hDualRaw hU.hM.hS (by have := hU.hM.hbDualRaw; omega) mem hk1 hk65
                (by omega : a + m ≤ k) (by omega : 2 ≤ m) (by omega : m ≤ 28) (by decide : (145 + 18) / 2 ≤ 156)
                hchol1 hG80 hgs213 hlb1 hrat_last hrat_all hrm1 (fun r hr => step0_aBound16_lt_10100 r (by omega))
                (step0_rtop_lll16_dual_wide (by omega) hm16 (by omega) hk65 hchol1 hG80 hgs213 hlb1 hlov1)
                hHm_pos ⟨z_ex, hz_nz, by rw [hHm_sq]; exact hz_le⟩
                (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
            have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
              dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
            have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
              rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
            have hrm_sf_e : ∀ t (ht : t < m), ∀ c : Fin k, (Bf ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ (13 + (145 + 18) / 2) := fun t ht c => by
              simpa only [hm16, ↓reduceIte] using hrm_sf t ht c
            obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
              step0_raw_post_inv_bounds hk65 haq le_rfl (by omega) (by decide : 13 + (145 + 18) / 2 ≤ 103)
                hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
            have hdmu_s : DMUPrefixEq sb a s1 sf :=
              dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf
            have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
                (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
              step0_chol_prefix_congr hchol1_a hdet_fnz
                (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
            obtain ⟨hsuff_old, hwit_old, hinter_old⟩ :=
              hInv_pres_tail m (by omega) (by omega) B1 Bf hchol1.hdet hdet_fnz hblk_s hsuff1 hwit1 hinter1
            have hbound_m : (∏ i ∈ Finset.range m, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (m : ℝ)) ≤
                ((hmCeil100k m : ℝ) / 100000) ^ 2 * gsSq (rowToCol Bf) (a + (m - 1)) := by
              have h1 := step0_gsSq_last_of_dualBlockStep hchol1.hdet hdet_fnz (by omega) (by omega)
                (mul_pos hHm_pos (Real.sqrt_pos.mpr (by norm_num))) hblk_s hbstep
              have h2 := step0_blich_10_16_eff_le_hmCeil (by omega) hm16
              have hgs_nn : 0 ≤ gsSq (rowToCol Bf) (a + (m - 1)) := by
                rw [gsSq_rowToCol_eq_gsSqQ Bf hdet_fnz (by omega)]; exact_mod_cast (bStar_props Bf hdet_fnz (a + (m - 1)) (by omega)).2.1.le
              exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hHm_pos.le (Real.sqrt_nonneg _)) h2 2) hgs_nn)
            refine ⟨sf, rf.mono (step0_cyU16Dual_le hk65 (by omega) hm16) (step0_cyU16Dual_le hk65 (by omega) hm16),
              hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
                (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
              hcsf, ?_⟩
            dsimp only [Inv]; rw [hBf_eq]
            refine ⟨hblk_f, hdet_sf_abs.trans hdet1, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a,
              fun l hl1 hl2 => ?_, fun l hl1 hl2 => hwit_old l (by omega) hl2, fun l hl1 hl2 B'' hdet'' hblk'' => ?_,
              dmuPrefixEq_trans hdmu1 hdmu_s⟩
            · by_cases hlm : l = m
              · subst hlm; exact hbound_m
              · exact hsuff_old l (by omega) hl2
            · by_cases hlm : l = m
              · subst hlm; exact step0_codim1_dual_interlace hchol1.hdet hdet_fnz hdet'' (by omega) (by omega) hblk_s hblk'' hmin_dual
              · exact hinter_old l (by omega) hl2 B'' hdet'' hblk''
        -- Core-10 Step 1: LLL(a, a+10) (Inv 10 → Q1)
        · refine ⟨hQ1_mem, fun s1 rt hrt hpc1 hra1 hargs hI => ?_⟩
          have hgl := (hbound_frozen 10 le_rfl (by omega) s1 hI).1
          obtain ⟨hLm, hLg, hgo⟩ := hInv_sub_pre 10 le_rfl (by omega) s1 hI
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol1, hsuff1, hwit1, hinter1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          let U10 : List (Option Nat) := List.replicate 11 none
          have hU10_ok : UVecOptValid 10 (subHalfDev B1 a 10) U10 :=
            ⟨by dsimp only [U10]; exact List.length_replicate, fun r hr v hv => by
              have : getOpt U10 r = none := by unfold getOpt U10; rw [List.getElem?_replicate, ite_eq_left (by omega)]
              rw [this] at hv; cases hv⟩
          have hIu : uvec16Inv sb k a 10 (by omega) B1 G U10 false s0 s1 := by
            have hBeq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
              dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm1 r.val r.isLt c.val c.isLt
            dsimp only [uvec16Inv]; rw [hBeq]
            exact ⟨step0_sameRowBlock_refl B1, rfl, hBm1, hgs1, hrow1, hB156_1, hchol1, hU10_ok, hdmu1⟩
          obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf⟩ :=
            (step0_uvec16_lll_step hU.hM mem hk1 hk65 (by decide : 1 ≤ 10) (by decide : 10 ≤ 28) (by omega : a + 10 ≤ k)
              (by decide : 145 ≤ 155) hG73 hG_const hLm hLg hL_lb87 hgl hgo (U := U10) (isRev := false) (s_ref := s0) (by decide : 72 ≤ 448)).run
              s1 rt hrt hpc1 hra1 hargs hIu
          obtain ⟨⟨hblk_s, hdet_s, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_a, _, hdmu_f⟩, hchol_f, hgs_f, hlb_f, hlov_f, hrm_f, _⟩ := hQf
          have hBf_eq : stateToMat sb k B_init sf = stateToMat sb k B1 sf := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
          obtain ⟨hsuff', hwit', hinter'⟩ :=
            hInv_pres_tail 10 le_rfl (by omega) B1 (stateToMat sb k B1 sf) hchol1.hdet hchol_f.hdet hblk_s hsuff1 hwit1 hinter1
          refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
          dsimp only [Q1, Inv]; rw [hBf_eq]
          exact ⟨⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub le_rfl (by omega) hblk_s),
            hdet_s.trans hdet1, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_a, hsuff', hwit', hinter', hdmu_f⟩,
            hchol_f, hgs_f, hlb_f, hlov_f, hrm_f⟩
        -- Core-10 Step 2: PrimRaw(a, 10) (Q1 → Q2)
        · refine ⟨hQ2_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ hQ1 => ?_⟩
          obtain ⟨⟨hblk1, hdet1, hBm1, _, hrow1, hB156_1, hchol1_a, hsuff1, hwit1, hinter1, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1⟩ := hQ1
          set B1 := stateToMat sb k B_init s1
          have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
            (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 145 + 12 ≤ 213))
          have hrat0 : ∀ r (hr : r < 10), gsSqQ B1 a (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B1 (a + r) (by omega) := fun r hr => by
            have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 10) (by omega) (fun i hi hai => by
              have := hlov1 (i - a) (by omega)
              simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
              (u := a) (v := a + r) le_rfl (by omega) (by omega)
            exact hs.trans (mul_le_mul_of_nonneg_right
              ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - a ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
              (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
          have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < 10), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
            have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 10) (by omega) (fun i hi hai => by
              have := hlov1 (i - a) (by omega)
              simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
              (u := a + l) (v := a + r) (by omega) (by omega) (by omega)
            exact hs.trans (mul_le_mul_of_nonneg_right
              ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - (a + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
              (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
          obtain ⟨y_ex, hy_nz, hy_le1, hy_le2⟩ := exists_short_primal_blichfeldt (R := B1) (a := a) (q := 10) (by decide) (by omega) hchol1.hdet
          let H10 : ℝ := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((10 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (10 : ℝ)))
          have hH10_pos : 0 < H10 := Real.sqrt_pos.mpr (by
            have hg : 0 < Real.Gamma ((10 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
            have hpi : 0 < Real.pi := Real.pi_pos; positivity)
          have hH10_sq : H10 ^ 2 = (2 / Real.pi) * (Real.Gamma ((10 : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (10 : ℝ)) :=
            Real.sq_sqrt (by have hg : 0 < Real.Gamma ((10 : ℝ) / 2 + 2) := Real.Gamma_pos_of_pos (by norm_num)
                             have hpi : 0 < Real.pi := Real.pi_pos; positivity)
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
            step0_primalSvpRaw_tight hU.hM.hPrimRaw hU.hM.hS (by have := hU.hM.hbPrimRaw; omega) mem hk1 hk65
              (by omega : a + 10 ≤ k) (by decide : 2 ≤ 10) (by decide : 10 ≤ 28) (by decide : (145 + 18) / 2 ≤ 156)
              hchol1 hG80 hgs213 hlb1 hrat0 hrat_all hrm1 (fun r hr => step0_aBound16_lt_10100 r (by omega))
              (step0_rtop_lll16_primal_wide (by decide) (by decide) (by omega) hk65 hchol1 hG80 hgs213 hlb1 hlov1)
              hH10_pos ⟨y_ex, hy_nz, hy_le1, by rw [hH10_sq]; exact hy_le2⟩
              (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
          have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
          have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
            rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
          have hrm_sf_e : ∀ t (ht : t < 10), ∀ c : Fin k, (Bf ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ (14 + (145 + 18) / 2) := fun t ht c => by
            simpa only [show (10 : Nat) ≤ 16 by decide, ↓reduceIte] using hrm_sf t ht c
          obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
            step0_raw_post_inv_bounds hk65 haq le_rfl (by omega) (by decide : 14 + (145 + 18) / 2 ≤ 103)
              hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
          have hdmu_s : DMUPrefixEq sb a s1 sf :=
            dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 (by omega) hmf
          have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol1_a hdet_fnz
              (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
          obtain ⟨hsuff', hwit', hinter'⟩ :=
            hInv_pres_tail 10 le_rfl (by omega) B1 Bf hchol1.hdet hdet_fnz hblk_s hsuff1 hwit1 hinter1
          have hcore10 : gsSq (rowToCol Bf) a ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 *
              (∏ i ∈ Finset.range 10, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / 10) := by
            have h1 := step0_gsSq_first_of_primalBlockStep hchol1.hdet hdet_fnz (by decide) (by omega)
              (mul_pos hH10_pos (Real.sqrt_pos.mpr (by norm_num))) hblk_s hbstep
            have h2 := step0_blich_10_16_eff_le_hmCeil le_rfl (by decide)
            have hp_nn : 0 ≤ (∏ i ∈ Finset.range 10, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / 10) :=
              Real.rpow_nonneg (Finset.prod_nonneg fun i hi => by
                have := Finset.mem_range.mp hi; rw [gsSq_rowToCol_eq_gsSqQ Bf hdet_fnz (by omega)]
                exact_mod_cast (bStar_props Bf hdet_fnz (a + i) (by omega)).2.1.le) _
            exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hH10_pos.le (Real.sqrt_nonneg _)) h2 2) hp_nn)
          refine ⟨sf, rf.mono (step0_cyU16Prim_le hk65 (by decide) (by decide)) (step0_cyU16Prim_le hk65 (by decide) (by decide)),
            hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
              (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by decide) hm'))),
            hcsf, ?_⟩
          dsimp only [Q2, Inv]; rw [hBf_eq]
          exact ⟨⟨hblk_f, hdet_sf_abs.trans hdet1, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hsuff', hwit', hinter', dmuPrefixEq_trans hdmu1 hdmu_s⟩, hcore10⟩
        -- Core-10 Step 3: LLL(a, a+10) (Q2 → Q3)
        · refine ⟨hQ3_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13', hx14', hx15'⟩ ⟨hI, hcore1⟩ => ?_⟩
          obtain ⟨hLm, hLg, hgo⟩ := hInv_sub_pre 10 le_rfl (by omega) s1 hI
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol1, hsuff1, hwit1, hinter1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hBf_def, hblk_s, hdet_s, hBm_f, hgs_f213, hrow_f, hB156_f, hlov_f, hchol_f, hchol_a, hbD_f, hdmu_s⟩ :=
            step0_lll_block_bD_spec hU.hM mem hk1 hk65 (by decide : 1 ≤ 10) (by omega : a + 10 ≤ k)
              hG73 hG_const hLm
              (fun ha => (hgo (a - 1) (by omega) (Or.inl (by omega))).trans (pow_le_pow_right₀ (by norm_num) (by decide : 145 + 12 ≤ 211)))
              hLg hBm1 hgs1 hrow1 hB156_1 hchol1 (by decide : 72 ≤ 448)
              hrt hpc1 hra1 hx10' hx11' hx12' hx13' hx14' hx15'
          have hBf_eq : stateToMat sb k B_init sf = Bf := by
            rw [hBf_def]; funext r c; dsimp only [stateToMat]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
          obtain ⟨hsuff', hwit', hinter'⟩ :=
            hInv_pres_tail 10 le_rfl (by omega) B1 Bf hchol1.hdet hchol_f.hdet hblk_s hsuff1 hwit1 hinter1
          have hgs_a_le : gsSq (rowToCol Bf) a ≤ gsSq (rowToCol B1) a := by
            have hba := (step0_bD_congr_block hchol1.hdet hchol_f.hdet hblk_s (by omega)).1
            have hba1 := hbD_f (a + 1) (by omega)
            have hsp : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
                (bD (gramMat M) (a + 1) : ℚ) = (bD (gramMat M) a : ℚ) * gsSqQ M a (by omega) := fun M hM => by
              rw [bD_eq_prod_gsSqQ M hM (by omega : a + 1 ≤ k), bD_eq_prod_gsSqQ M hM (by omega : a ≤ k), Fin.prod_univ_castSucc]; rfl
            have hba_pos : (0 : ℚ) < (bD (gramMat B1) a : ℚ) := by
              rw [bD_eq_prod_gsSqQ B1 hchol1.hdet (by omega : a ≤ k)]
              exact Finset.prod_pos fun (j : Fin a) _ => (bStar_props B1 hchol1.hdet j.val (by omega)).2.1
            have hbaQ : (bD (gramMat Bf) a : ℚ) = (bD (gramMat B1) a : ℚ) := by exact_mod_cast hba
            have hba1Q : (bD (gramMat Bf) (a + 1) : ℚ) ≤ (bD (gramMat B1) (a + 1) : ℚ) := by exact_mod_cast hba1
            rw [hsp Bf hchol_f.hdet, hsp B1 hchol1.hdet, hbaQ] at hba1Q
            have hleQ := le_of_mul_le_mul_left hba1Q hba_pos
            rw [gsSq_rowToCol_eq_gsSqQ Bf hchol_f.hdet (by omega), gsSq_rowToCol_eq_gsSqQ B1 hchol1.hdet (by omega)]
            exact_mod_cast hleQ
          have hcore' : gsSq (rowToCol Bf) a ≤ ((hmCeil100k 10 : ℝ) / 100000) ^ 2 *
              (∏ i ∈ Finset.range 10, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / 10) := by
            rw [step0_gsSq_prod_congr_block hchol1.hdet hchol_f.hdet hblk_s (by omega)]
            exact hgs_a_le.trans hcore1
          refine ⟨sf, rf, hpcf, hmf, hcsf, ?_⟩
          dsimp only [Q3, Q2, Inv]; rw [hBf_eq]
          exact ⟨⟨⟨step0_sameRowBlock_trans hblk1 (step0_sameRowBlock_of_sub le_rfl (by omega) hblk_s),
            hdet_s.trans hdet1, hBm_f, hgs_f213, hrow_f, hB156_f, hchol_a, hsuff', hwit', hinter', dmuPrefixEq_trans hdmu1 hdmu_s⟩, hcore'⟩,
            hchol_f, hlov_f⟩
        -- Core-10 Step 4: SizeRedRng(a+10, a+q) (Q3 → Q4)
        · refine ⟨hQ4_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩ ⟨⟨hI, hcore1⟩, hchol10, hlov10⟩ => ?_⟩
          have hfr1 := hbound_frozen 10 le_rfl (by omega) s1 hI
          obtain ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, hsuff1, hwit1, hinter1, hdmu1⟩ := hI
          set B1 := stateToMat sb k B_init s1
          -- Prove the global ratio bound on [a, a + q): gsSqQ B1 s ≤ 2^33 * (136/100)^(u - s) * gsSqQ B1 u!
          have hrel_q : ∀ s u (_ : a ≤ s) (_ : s ≤ u) (_ : u < a + q),
              gsSqQ B1 s (by omega) ≤ (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - s) * gsSqQ B1 u (by omega) := by
            -- Step A: within [a, a + 16), every adjacent pair satisfies gsSqQ r ≤ (136/100) * gsSqQ (r + 1)!
            have hstep16 : ∀ r (hr : r + 1 < a + 16), a ≤ r →
                gsSqQ B1 r (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B1 (r + 1) (by omega) := fun r hr har => by
              by_cases hr9 : r + 1 < a + 10
              · have h := hlov10 (r - a) (by omega)
                simpa only [show a + (r - a) = r by omega, show r + 1 = a + (r - a) + 1 by omega] using h
              · have hl : r + 2 - a ≤ 16 := by omega
                have h := hinter1 (r + 2 - a) (by omega) hl B1 hchol10.hdet (step0_sameRowBlock_refl B1)
                have h1 : gsSqQ B1 (a + (r + 2 - a) - 2) (by omega) = gsSqQ B1 r (by omega) := by congr 1; omega
                have h2 : gsSqQ B1 (a + (r + 2 - a) - 1) (by omega) = gsSqQ B1 (r + 1) (by omega) := by congr 1; omega
                rw [h1, h2] at h
                exact h.trans (mul_le_mul_of_nonneg_right (by norm_num : (4008 / 2998 : ℚ) ≤ 136 / 100)
                  (bStar_props B1 hchol10.hdet (r + 1) (by omega)).2.1.le)
            intro s u hsa hsu huq
            by_cases hu16 : u < a + 16
            · have h1 := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 16) (by omega) hstep16 hsa hsu hu16
              have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
              have hnn : 0 ≤ (136 / 100 : ℚ) ^ (u - s) * gsSqQ B1 u (by omega) :=
                mul_nonneg (by positivity) (bStar_props B1 hchol10.hdet u (by omega)).2.1.le
              calc gsSqQ B1 s (by omega) ≤ 1 * ((136 / 100 : ℚ) ^ (u - s) * gsSqQ B1 u (by omega)) := by rw [one_mul]; exact h1
                _ ≤ (2 : ℚ) ^ 33 * ((136 / 100 : ℚ) ^ (u - s) * gsSqQ B1 u (by omega)) := mul_le_mul_of_nonneg_right h2 hnn
                _ = _ := by ring
            · by_cases hs16 : s < a + 16
              · have h1 := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 16) (by omega) hstep16 hsa (by omega : s ≤ a + 15) (by omega)
                have h2 := (step0_wedge_telescope_dual_gen (k := k) (a := a) (q := q) (m := 16) (m_hi := u - a + 1)
                  hchol10.hdet haq hq28 le_rfl (by omega) (by omega) (fun l hl1 hl2 => hwit1 l (by omega) (by omega))).2
                have h2a : gsSqQ B1 (a + 16 - 1) (by omega) = gsSqQ B1 (a + 15) (by omega) := by congr 1
                have h2b : gsSqQ B1 (a + (u - a + 1) - 1) (by omega) = gsSqQ B1 u (by omega) := by congr 1; omega
                rw [h2a, h2b] at h2
                calc gsSqQ B1 s (by omega)
                    ≤ (136 / 100 : ℚ) ^ (a + 15 - s) * gsSqQ B1 (a + 15) (by omega) := h1
                  _ ≤ (136 / 100 : ℚ) ^ (a + 15 - s) * ((2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - a + 1 - 16) * gsSqQ B1 u (by omega)) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
                  _ = (2 : ℚ) ^ 33 * ((136 / 100 : ℚ) ^ (a + 15 - s) * (136 / 100 : ℚ) ^ (u - a + 1 - 16)) * gsSqQ B1 u (by omega) := by ring
                  _ = (2 : ℚ) ^ 33 * (136 / 100 : ℚ) ^ (u - s) * gsSqQ B1 u (by omega) := by
                      rw [← pow_add, show (a + 15 - s) + (u - a + 1 - 16) = u - s by omega]
              · by_cases hsu_eq : s = u
                · subst hsu_eq; rw [Nat.sub_self, pow_zero, mul_one]
                  have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 33 := one_le_pow₀ (by norm_num)
                  exact le_mul_of_one_le_left (bStar_props B1 hchol10.hdet s (by omega)).2.1.le h1
                · have h2 := (step0_wedge_telescope_dual_gen (k := k) (a := a) (q := q) (m := s - a + 1) (m_hi := u - a + 1)
                    hchol10.hdet haq hq28 (by omega) (by omega) (by omega) (fun l hl1 hl2 => hwit1 l (by omega) (by omega))).2
                  have h2a : gsSqQ B1 (a + (s - a + 1) - 1) (by omega) = gsSqQ B1 s (by omega) := by congr 1; omega
                  have h2b : gsSqQ B1 (a + (u - a + 1) - 1) (by omega) = gsSqQ B1 u (by omega) := by congr 1; omega
                  have h2c : u - a + 1 - (s - a + 1) = u - s := by omega
                  rwa [h2a, h2b, h2c] at h2
          set Gsr := step0GEnv B1 a q haq G
          have hGa_nn : 0 ≤ G a := by linarith only [hchol10.hG_ge1 a]
          have hGsr_k : Gsr k = (2 : ℚ) ^ 33 * G a := step0GEnv_ge_end haq haq
          have hGsr_le73 : Gsr k ≤ (2 : ℚ) ^ 73 := by
            rw [hGsr_k, ← hG_const k (by omega)]
            calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
              _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
          have hGsr_le80 : Gsr k ≤ (2 : ℚ) ^ 80 := hGsr_le73.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
          have hGsr_ge1 : ∀ r, 1 ≤ Gsr r := fun r => by
            by_cases hra : r < a
            · dsimp only [Gsr]; rw [step0GEnv_lt haq hra]; exact hchol10.hG_ge1 r
            · exact (hchol10.hG_ge1 a).trans (step0GEnv_ge_Ga hchol10.hdet haq hGa_nn (by omega))
          have hGsr_le_k : ∀ r ≤ k, Gsr r ≤ Gsr k := fun r hr => by
            rw [hGsr_k]; exact step0GEnv_le_top hchol10.hdet haq hGa_nn hchol10.hG_le hG_const hr hrel_q
          -- On [a, a+10), B1 is 0.99-LLL, so step0GEnv B1 a q haq G r = G a for all a ≤ r < a + 10!
          have hGsr_eq_lt10 : ∀ r < a + 10, Gsr r = G r := fun r hr => by
            by_cases hra : r < a
            · exact step0GEnv_lt haq hra
            · rw [hG_const r (by omega)]
              refine le_antisymm ?_ (step0GEnv_ge_Ga hchol10.hdet haq hGa_nn (by omega))
              unfold Gsr step0GEnv; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              refine Finset.sup'_le _ _ fun s hs => ?_
              have ⟨hsa, hsr⟩ := Finset.mem_Icc.mp hs
              rw [dite_eq_left (by omega : s < k)]
              have h1 := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 10) (by omega)
                (fun i hi hai => by have := hlov10 (i - a) (by omega); simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
                hsa hsr (by omega)
              have hden : (0 : ℚ) < (136 / 100 : ℚ) ^ (r - s) * gsSqQ B1 r (by omega) :=
                mul_pos (by positivity) (bStar_props B1 hchol10.hdet r (by omega)).2.1
              rw [div_le_iff₀ hden]
              have hm := mul_le_mul_of_nonneg_left h1 hGa_nn; linarith only [hm]
          have hchol_sr0 : FPCholeskyInvTight B1 (fun i j => getS s1 (muTriAddr sb i j) 7)
              (fun i => getS s1 (dEntryAddr sb i) 14) (a + 10) 384 0 (136 / 100) Gsr :=
            { hi := by omega, hdet := hchol10.hdet, halpha_ge := hchol10.halpha_ge, halpha_le := hchol10.halpha_le,
              hG_ge1 := hGsr_ge1, hG_le := hGsr_le_k,
              hG_big := fpCholeskyInvTight_hG_big_80 hk65 hGsr_le80,
              hlow0 := fun h0 => by rw [hGsr_eq_lt10 0 (by omega)]; exact hchol10.hlow0 h0,
              hD0_exact := hchol10.hD0_exact, hmu := hchol10.hmu,
              hlov := fun r hr => by rw [hGsr_eq_lt10 r (by omega), hGsr_eq_lt10 (r + 1) (by omega)]; exact hchol10.hlov r hr,
              hD_err := fun r hr => by rw [hGsr_eq_lt10 r (by omega)]; exact hchol10.hD_err r hr,
              hMU_err := fun r l hr hl => by rw [hGsr_eq_lt10 l (by omega)]; exact hchol10.hMU_err r l hr hl,
              hMU0_err := hchol10.hMU0_err }
          have hlov_all : ∀ r (hr : r + 1 < a + q),
              gsSqS B1 r (by omega) 0 * Gsr r ≤ (136 / 100 : ℚ) * gsSqS B1 (r + 1) (by omega) 0 * Gsr (r + 1) := fun r hr => by
            simp only [gsSqS_zero]
            by_cases hra : r + 1 < a + 10
            · rw [hGsr_eq_lt10 r (by omega), hGsr_eq_lt10 (r + 1) hra]
              simpa only [gsSqS_zero] using hchol10.hlov r hra
            · exact step0GEnv_lov hchol10.hdet haq (by omega) hr
          have hB1_eq : stateToMat sb k B1 s1 = B1 := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm1 r.val r.isLt c.val c.isLt
          have hInv_sr0 : SizeRedRngInvS8 sb k k (a + 10) (a + q) haq le_rfl B1 Gsr (a + 10) s1 := by
            dsimp only [SizeRedRngInvS8]; rw [hB1_eq]
            refine ⟨le_rfl, by omega, sameRowLat_refl B1, rfl, fun _ _ _ => rfl, hBm1, hgs1,
              fun r _ hrk => hrow1 r hrk, fun r _ hrk => hB156_1 r hrk,
              fun _ => by
                rw [hGsr_eq_lt10 0 (by omega)]; exact hchol10.hlow0 (by omega),
              hlov_all,
              fun r hr _ => ⟨fun j => if j = ⟨r, hr⟩ then 1 else 0,
                fun j hj => ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                fun col => by rw [Finset.sum_eq_single ⟨r, hr⟩]; · simp only [↓reduceIte, one_mul]
                              · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
                              · intro h; exact absurd (Finset.mem_univ _) h⟩,
              hchol_sr0⟩
          obtain ⟨sf, rf, hpcf, hmf, hcsf, hInv_srf⟩ :=
            step0_fpSizeRedRng_s8 hU.hM.hSizeRedRng hU.hM.hL (by have := hU.hM.hbSizeRedR; omega) mem hk1 hk65
              (by omega : a + 10 ≤ a + q) haq le_rfl hGsr_le80 hInv_sr0 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
          obtain ⟨_, _, hlat_f, hdet_f, hfix_f, hBm_f, hgs_f, hrow_f, hB156_f, _, _, hspan_f, hchol_f⟩ := hInv_srf
          set Bf := stateToMat sb k B1 sf
          have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat, Bf]; rw [ite_eq_left r.isLt, ite_eq_left r.isLt]
          have hspan_all : ∀ r : Fin k, ∃ c : Fin k → Int, (∀ j : Fin k, r.val < j.val → c j = 0) ∧
              ∀ col : Fin k, Bf r col = ∑ j : Fin k, c j * B1 j col := fun r => by
            by_cases hr : r.val < a + q
            · exact hspan_f r.val r.isLt hr
            · exact ⟨fun j => if j = r then 1 else 0, fun j hj => ite_eq_right (fun h => by subst h; omega),
                fun col => by rw [congrFun (hfix_f r.val r.isLt (Or.inr (by omega))) col, Finset.sum_eq_single r]
                              · simp only [↓reduceIte, one_mul]
                              · intro j _ hne; simp only [hne, ↓reduceIte, zero_mul]
                              · intro h; exact absurd (Finset.mem_univ r) h⟩
          have hgs_eq_all : ∀ r (hr : r < k), gsSqQ Bf r hr = gsSqQ B1 r hr :=
            step0_gsSq_eq_of_lowerTri hchol10.hdet (by rw [hdet_f]) hspan_all
          have hblk_sr : SameRowBlock a q B1 Bf :=
            { sameLat := hlat_f.symm
              fixLeft := fun r hr => hfix_f r.val r.isLt (Or.inl (by omega))
              fixRight := fun r hr => hfix_f r.val r.isLt (Or.inr hr)
              spanBlock := fun r _ hr2 => by
                obtain ⟨c, hc0, hc⟩ := hspan_f r.val r.isLt hr2
                exact ⟨c, fun j hj => hc0 j (by omega), hc⟩ }
          have hGsr_eq_Bf : step0GEnv Bf a q haq G = Gsr := funext fun r => by
            unfold Gsr step0GEnv
            split_ifs with h1 h2
            · rfl
            · refine Finset.sup'_congr _ rfl fun s hs => ?_
              have ⟨_, hsr⟩ := Finset.mem_Icc.mp hs
              rw [dite_eq_left (by omega : s < k), dite_eq_left (by omega : s < k),
                  hgs_eq_all s (by omega), hgs_eq_all r (by omega)]
            · rfl
          have hdmu_sr : DMUPrefixEq sb a s1 sf :=
            dmuPrefixEq_mono (by omega : a ≤ a + 10) (dmuPrefixEq_of_srRngMod (by have := mem.hsb_lt; omega) hk65 (by omega) haq hmf)
          have hchol_a : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol_a1 hchol_f.hdet (fun i hi hia => hblk_sr.fixLeft ⟨i, hi⟩ hia) hdmu_sr.1 hdmu_sr.2
          have hcy_sr : (a + q - (a + 10)) * SR_RNG_ROW_CYC + 50 ≤ 10 ^ 18 :=
            step0_srRng_cyc_le_1e18 (by omega : a + q - (a + 10) ≤ 65)
          have hgsR_eq : ∀ r < k, gsSq (rowToCol Bf) r = gsSq (rowToCol B1) r := fun r hr => by
            rw [gsSq_rowToCol_eq_gsSqQ Bf hchol_f.hdet hr, hgs_eq_all r hr, ← gsSq_rowToCol_eq_gsSqQ B1 hchol10.hdet hr]
          refine ⟨sf, rf.mono hcy_sr hcy_sr, hpcf,
            fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
              ((s8_submods_in_work (lo := a + 10) (hi := a + q) hk65 (by omega)).2.2 hm'))),
            hcsf, ?_⟩
          dsimp only [Q4]; rw [hBf_eq, hGsr_eq_Bf]
          refine ⟨step0_sameRowBlock_trans hblk1 hblk_sr, by rw [hdet_f]; exact hdet1, hBm_f, hgs_f,
            fun r hr => hrow_f r hr hr, fun r hr => hB156_f r hr hr, hchol_a,
            fun l hl1 hl2 => by
              have hprod : ∏ i ∈ Finset.range l, gsSq (rowToCol Bf) (a + i) = ∏ i ∈ Finset.range l, gsSq (rowToCol B1) (a + i) :=
                Finset.prod_congr rfl fun i hi => hgsR_eq (a + i) (by have := Finset.mem_range.mp hi; omega)
              rw [hprod, hgsR_eq (a + (l - 1)) (by omega)]; exact hsuff1 l (by omega) hl2,
            dmuPrefixEq_trans hdmu1 hdmu_sr,
            by
              have hprod : ∏ i ∈ Finset.range 10, gsSq (rowToCol Bf) (a + i) = ∏ i ∈ Finset.range 10, gsSq (rowToCol B1) (a + i) :=
                Finset.prod_congr rfl fun i hi => hgsR_eq (a + i) (by have := Finset.mem_range.mp hi; omega)
              rw [hprod, hgsR_eq a (by omega)]; exact hcore1,
            fun r hr => by rw [hgs_eq_all (a + r) (by omega), hgs_eq_all (a + r + 1) (by omega)]; exact hlov10 r hr,
            fun r hr hrq => by
              rw [hgs_eq_all (a + r) (by omega)]
              by_cases hr9 : r = 9
              · subst hr9
                have h9 := hfr1.1 B1 hchol10.hdet (step0_sameRowBlock_refl B1)
                have heq : gsSqQ B1 (a + 10 - 1) (by omega) = gsSqQ B1 (a + 9) (by omega) := by congr 1
                rwa [heq] at h9
              · exact hfr1.2 r (by omega) hrq,
            hchol_f⟩
        -- Core-10 Step 5: Final PrimRaw(a, q) (Q4 → Qfinal)
        · refine ⟨hQfinal_mem, fun s1 rt hrt hpc1 hra1 ⟨hx10', hx11', hx12', hx13'⟩
            ⟨hblk1, hdet1, hBm1, hgs1, hrow1, hB156_1, hchol_a1, hsuff1, hdmu1, hcore1, hlov10, hfr9, hchol_q⟩ => ?_⟩
          set B1 := stateToMat sb k B_init s1
          set Gsr := step0GEnv B1 a q haq G
          have hGsr_le80 : Gsr k ≤ (2 : ℚ) ^ 80 := by
            dsimp only [Gsr]; rw [step0GEnv_ge_end haq haq, ← hG_const k (by omega)]
            calc (2 : ℚ) ^ 33 * G k ≤ (2 : ℚ) ^ 33 * (2 : ℚ) ^ 40 := mul_le_mul_of_nonneg_left hGk_le (by positivity)
              _ = (2 : ℚ) ^ 73 := by rw [← pow_add]
              _ ≤ (2 : ℚ) ^ 80 := pow_le_pow_right₀ (by norm_num) (by decide)
          -- gsSqQ B1 l ≤ 2^149 for ALL l < a + q!
          have hgs149 : ∀ l (hl : l < a + q), gsSqQ B1 l (by omega) ≤ (2 : ℚ) ^ 149 := fun l hl => by
            by_cases hla : l < a
            · rw [step0_gsSq_eq_outside_block hchol0.hdet hchol_q.hdet hblk1 haq (by omega) (Or.inl hla)]
              exact (hgs_out0 l (by omega) (Or.inl hla)).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast0 + 12 ≤ 149))
            · by_cases hl10 : l < a + 10
              · have h1 := step0_siegel_ratio_le (B := B1) (a := a) (b := a + 10) (by omega)
                  (fun i hi hai => by have := hlov10 (i - a) (by omega); simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
                  (by omega) (by omega : l ≤ a + 9) (by omega)
                have h9 := hfr9 9 le_rfl (by omega)
                calc gsSqQ B1 l (by omega)
                    ≤ (136 / 100 : ℚ) ^ (a + 9 - l) * gsSqQ B1 (a + 9) (by omega) := h1
                  _ ≤ (136 / 100 : ℚ) ^ 9 * (2 : ℚ) ^ 145 :=
                      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) h9 (bStar_props B1 hchol_q.hdet (a + 9) (by omega)).2.1.le (by positivity)
                  _ ≤ (2 : ℚ) ^ 4 * (2 : ℚ) ^ 145 := mul_le_mul_of_nonneg_right s8b_siegel_9_le_16 (by positivity)
                  _ = (2 : ℚ) ^ 149 := by rw [← pow_add]
              · have h1 := hfr9 (l - a) (by omega) (by omega)
                have heq : gsSqQ B1 (a + (l - a)) (by omega) = gsSqQ B1 l (by omega) := by congr 1; omega
                rw [heq] at h1; exact h1.trans (pow_le_pow_right₀ (by norm_num) (by decide : 145 ≤ 149))
          -- rowMax ≤ 2^77 on [a, a + q)!
          have hrm77 : ∀ t (ht : t < q), ∀ c : Fin k, (B1 ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ 77 := fun t ht c => by
            have hrow_t := step0_rowSq_le_of_gsSq hchol_q.hdet hk65 haq hgs149
              (fun i hi j hj => hchol_q.hmu i j hi hj) (a + t) (by omega)
            exact step0_rowMax_le_of_rowSq (by omega)
              (hrow_t.trans (pow_le_pow_right₀ (by norm_num) (by decide : 149 + 5 ≤ 2 * 77))) c
          -- hgs_rat_all ≤ 2^50 via hchol_q.hlov with Gsr!
          have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
            have htele : ∀ d (_ : l + d < q), gsSqQ B1 (a + l) (by omega) * Gsr (a + l) ≤
                (136 / 100 : ℚ) ^ d * (gsSqQ B1 (a + l + d) (by omega) * Gsr (a + l + d)) := by
              intro d; induction d with
              | zero => intro _; rw [pow_zero, one_mul]; exact le_of_eq (by congr 1)
              | succ d ih =>
                intro hd
                have h1 := ih (by omega)
                have h2 := hchol_q.hlov (a + l + d) (by omega); simp only [gsSqS_zero] at h2
                calc gsSqQ B1 (a + l) (by omega) * Gsr (a + l)
                    ≤ (136 / 100 : ℚ) ^ d * (gsSqQ B1 (a + l + d) (by omega) * Gsr (a + l + d)) := h1
                  _ ≤ (136 / 100 : ℚ) ^ d * ((136 / 100 : ℚ) * gsSqQ B1 (a + l + d + 1) (by omega) * Gsr (a + l + d + 1)) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
                  _ = (136 / 100 : ℚ) ^ (d + 1) * (gsSqQ B1 (a + l + (d + 1)) (by omega) * Gsr (a + l + (d + 1))) := by
                      have hgs_eq : gsSqQ B1 (a + l + (d + 1)) (by omega) = gsSqQ B1 (a + l + d + 1) (by omega) := by congr 1
                      have hG_eq : Gsr (a + l + (d + 1)) = Gsr (a + l + d + 1) := by congr 1
                      rw [pow_succ, hgs_eq, hG_eq]; ring
            have h1 := htele (r - l) (by omega)
            have hidx : a + l + (r - l) = a + r := by omega
            have hGa_pos : 0 < G a := by linarith only [hchol0.hG_ge1 a]
            have hG_lo : G a ≤ Gsr (a + l) := step0GEnv_ge_Ga hchol_q.hdet haq hGa_pos.le (by omega)
            have hG_hi : Gsr (a + r) ≤ (2 : ℚ) ^ 33 * G a := by
              rw [← step0GEnv_ge_end haq haq (G_orig := G)]; exact hchol_q.hG_le (a + r) (by omega)
            have hpow : (136 / 100 : ℚ) ^ (r - l) ≤ (2 : ℚ) ^ 13 :=
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : r - l ≤ 28)).trans step0_siegel_pow_28_le
            have hmul : gsSqQ B1 (a + l) (by omega) * G a ≤ ((2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega)) * G a := by
              have h1' : gsSqQ B1 (a + l) (by omega) * Gsr (a + l) ≤
                  (136 / 100 : ℚ) ^ (r - l) * (gsSqQ B1 (a + r) (by omega) * Gsr (a + r)) := by simpa only [hidx] using h1
              calc gsSqQ B1 (a + l) (by omega) * G a
                  ≤ gsSqQ B1 (a + l) (by omega) * Gsr (a + l) := mul_le_mul_of_nonneg_left hG_lo (bStar_props B1 hchol_q.hdet _ _).2.1.le
                _ ≤ (136 / 100 : ℚ) ^ (r - l) * (gsSqQ B1 (a + r) (by omega) * Gsr (a + r)) := h1'
                _ ≤ (2 : ℚ) ^ 13 * (gsSqQ B1 (a + r) (by omega) * ((2 : ℚ) ^ 33 * G a)) :=
                    mul_le_mul hpow (mul_le_mul_of_nonneg_left hG_hi (bStar_props B1 hchol_q.hdet _ _).2.1.le)
                      (mul_nonneg (bStar_props B1 hchol_q.hdet _ _).2.1.le (by linarith only [hchol_q.hG_ge1 (a + r)])) (by positivity)
                _ = ((2 : ℚ) ^ 46 * gsSqQ B1 (a + r) (by omega)) * G a := by rw [show (2 : ℚ) ^ 46 = (2 : ℚ) ^ 13 * (2 : ℚ) ^ 33 by rw [← pow_add]]; ring
                _ ≤ ((2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega)) * G a :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (bStar_props B1 hchol_q.hdet _ _).2.1.le) hGa_pos.le
            exact le_of_mul_le_mul_right hmul hGa_pos
          -- hgs_lb ≥ 2^{-100} via hL_min / gsSqQ 0 ≥ 1 + hrat_all!
          have hgs_lb : ∀ j (hj : j < q), (1 : ℚ) / (2 : ℚ) ^ 115 ≤ gsSqQ B1 (a + j) (by omega) := fun j hj => by
            have ha_ge : (1 : ℚ) / (2 : ℚ) ^ 63 ≤ gsSqQ B1 a (by omega) := by
              by_cases ha0 : a = 0
              · subst ha0
                have h0 : (1 : ℚ) ≤ gsSqQ B1 0 (by omega) := by
                  have hpos : (0 : ℚ) < (bD (gramMat B1) 1 : ℚ) := by
                    rw [bD_eq_prod_gsSqQ B1 hchol_q.hdet (by omega : 1 ≤ k), Fin.prod_univ_one]
                    exact (bStar_props B1 hchol_q.hdet 0 (by omega)).2.1
                  have h1 : (1 : Int) ≤ bD (gramMat B1) 1 := by have : (0 : Int) < bD (gramMat B1) 1 := Int.cast_pos.mp hpos; omega
                  have hQ : (1 : ℚ) ≤ (bD (gramMat B1) 1 : ℚ) := by exact_mod_cast h1
                  rwa [bD_eq_prod_gsSqQ B1 hchol_q.hdet (by omega : 1 ≤ k), Fin.prod_univ_one] at hQ
                exact (by norm_num : (1 : ℚ) / (2 : ℚ) ^ 63 ≤ 1).trans h0
              · exact (hL_lb (by omega)).trans
                  (gsSqQ_ge_of_inBlockSpan hchol0.hdet hchol_q.hdet (by omega) haq hblk1 (hL_min (by omega)))
            have hr0 := hrat_all 0 j (Nat.zero_le j) hj
            have ha0_eq : gsSqQ B1 (a + 0) (by omega) = gsSqQ B1 a (by omega) := by congr 1
            rw [ha0_eq] at hr0
            rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 115)]
            have hmul := mul_le_mul_of_nonneg_left hr0 (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 63)
            have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ 63 * gsSqQ B1 a (by omega) := by
              rwa [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 63), mul_comm] at ha_ge
            calc (1 : ℚ) ≤ (2 : ℚ) ^ 63 * gsSqQ B1 a (by omega) := hge1
              _ ≤ (2 : ℚ) ^ 63 * ((2 : ℚ) ^ 50 * gsSqQ B1 (a + j) (by omega)) := hmul
              _ = (2 : ℚ) ^ 113 * gsSqQ B1 (a + j) (by omega) := by rw [← mul_assoc, ← pow_add]
              _ ≤ (2 : ℚ) ^ 115 * gsSqQ B1 (a + j) (by omega) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (bStar_props B1 hchol_q.hdet _ _).2.1.le
              _ = gsSqQ B1 (a + j) (by omega) * (2 : ℚ) ^ 115 := mul_comm _ _
          have ⟨hRtop, hrat0⟩ := step0_rtop_core10_primal_wide hq17 hq28 haq hk65 hchol_q hGsr_le80 hgs1 hgs_lb hlov10 hcore1
            (fun l hl1 hl2 => hsuff1 l (by omega) hl2)
          obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, _⟩ :=
            step0_primalSvpRaw_tight hU.hM.hPrimRaw hU.hM.hS (by have := hU.hM.hbPrimRaw; omega) mem hk1 hk65
              haq hq2 hq28 (by decide : 77 ≤ 156) hchol_q hGsr_le80 hgs1 hgs_lb hrat0 hrat_all hrm77
              (fun r hr => step0_aBound28_lt_10100 r (by omega)) hRtop
              hH_pos (hex_short B1 hchol_q.hdet)
              (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hrt hpc1 hra1 hx10' hx11' hx12' hx13'
          have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
            dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
          have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
            rw [hz, abs_zero] at hdet_sf_abs; exact hchol_q.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
          have hrm_sf99 : ∀ t (ht : t < q), ∀ c : Fin k, (Bf ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ 99 := fun t ht c => by
            have h1 := hrm_sf t ht c; rw [ite_eq_right (by omega : ¬q ≤ 16)] at h1; exact h1
          obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
            step0_raw_post_inv_bounds hk65 haq le_rfl le_rfl (by decide : 99 ≤ 103)
              hchol_q.hdet hdet_sf_abs hblk1 hblk_s hrm_sf99 hrow1 hB156_1 hgs1
          have hdmu_s : DMUPrefixEq sb a s1 sf :=
            dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 haq hmf
          have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
              (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
            step0_chol_prefix_congr hchol_a1 hdet_fnz
              (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
          have hbstep0 := step0_blockStep_congr_left hchol0.hdet hchol_q.hdet (by omega) haq hblk1
            (Or.inl le_rfl) (by omega) (Or.inr le_rfl) haq hbstep
          refine ⟨sf, rf.mono (step0_cy28Prim_le hk65 hq17 hq28) (step0_cy28Prim_le hk65 hq17 hq28),
            hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
              (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
            hcsf, ?_⟩
          dsimp only [Qfinal]; rw [hBf_eq]
          exact ⟨hblk_f, hdet_sf_abs.trans hdet1, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hbstep0, dmuPrefixEq_trans hdmu1 hdmu_s⟩ }
  obtain ⟨sf, rf, hpcf, hmf, hcsf, hQf⟩ :=
    fpS8Primal28_spec hslice hU hmy mem hq2 hq28 (by omega : a + q ≤ 65) hret C
      (fun s1 hme => uvec16Inv_of_stk_memExcept mem.hsb_lt hk65 (le_rfl : 504 ≤ 504) hme hI0)
      hpc hra hx10 hx11 hx12 hx13
  exact ⟨sf, stateToMat sb k B_init sf, rf, hpcf, hmf, hcsf, hQf⟩


end Submission.Tower
