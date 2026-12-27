import Submission.AepsDim33Math
import Submission.AepsExec
import Submission.AepsEnumCycleCaps
import Submission.RiscvMainBase

/-!
# End-to-End `dim-33` AEPS Wiring (`certificate_dim33`)

Thin RV64IM wiring layer connecting `Submission.AepsDim33Math` (pure-math
phase invariants) with `Submission.AepsExec`, `Submission.AepsEnumCycleCaps`,
and `Submission.RiscvMainBase` to discharge `certificate_dim33`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsDim33Wire

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.EuclidAsm
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds HermiteSVP.AepsOpClosure
open HermiteSVP.AepsWindowCerts HermiteSVP.AepsPhasedClosure HermiteSVP.AepsPhaseRunner
open HermiteSVP.AepsEnumCycleCaps HermiteSVP.Dim33Schedules HermiteSVP.Compose
open HermiteSVP.ScheduleSoundness Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## 1. Phased Step Contract Builder from Per-Opcode Handlers -/

section PhasedDispatch

/-- Build `AepsPhasedStepContract ctx PhaseInv` from `aeps_dispatch_op` plus three phased
per-opcode handlers at `lbl_aeps_do_lll`, `lbl_aeps_do_primal`, and `lbl_aeps_do_dual`
(where `PhaseInv` depends only on `readB s bBase k` and the remaining opcode suffix). -/
theorem aeps_phased_step_contract_of_handlers {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : Nat}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (PhaseInv : List AepsOp → (Fin k → Fin k → Int) → Prop)
    (hptr_ok : ∀ ptr, ptr + 8 ≤ MEMORY_BYTES ∧ ptr % 8 = 0 ∧
      regions.permits image ptr 8 false = true → ptr + 8 ≤ 2 ^ 64)
    (hlll : ∀ (s : State) (a c ptr : Nat) (rest : List AepsOp),
      a < c → c ≤ k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_lll) →
      AepsInv ctx s →
      PhaseInv (.lll a c :: rest) (readB s bBase k) →
      rdW s (sb + 264) = BitVec.ofNat 64 a →
      rdW s (sb + 272) = BitVec.ofNat 64 c →
      rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8) →
      rdW s (sb + 296) = BitVec.ofNat 64 rest.length →
      ∃ sf : State,
        GuardedRunsLe regions s sf (7 + cBlockLLL k L) (7 + cBlockLLL k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        PhaseInv rest (readB sf bBase k) ∧
        rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
        rdW sf (sb + 296) = BitVec.ofNat 64 rest.length ∧
        OpSpec k hermiteR (.lll a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ)
    (hprimal : ∀ (s : State) (a c ptr : Nat) (rest : List AepsOp),
      a < c → c ≤ k → c - a ≤ 16 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_primal) →
      AepsInv ctx s →
      PhaseInv (.primalSvp a c :: rest) (readB s bBase k) →
      rdW s (sb + 264) = BitVec.ofNat 64 a →
      rdW s (sb + 272) = BitVec.ofNat 64 c →
      rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8) →
      rdW s (sb + 296) = BitVec.ofNat 64 rest.length →
      ∃ sf : State,
        GuardedRunsLe regions s sf
          (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
            cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L)
          (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
            cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
        AepsInv ctx sf ∧
        PhaseInv rest (readB sf bBase k) ∧
        rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
        rdW sf (sb + 296) = BitVec.ofNat 64 rest.length ∧
        OpSpec k hermiteR (.primalSvp a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ)
    (hdual : ∀ (s : State) (a c ptr : Nat) (rest : List AepsOp),
      a < c → c ≤ k → c - a ≤ 16 →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_dual) →
      AepsInv ctx s →
      PhaseInv (.dualSvp a c :: rest) (readB s bBase k) →
      False) :
    AepsPhasedStepContract ctx (fun ops s => PhaseInv ops (readB s bBase k)) := by
  intro s op rest ptr hpc hinv hphase h288 h296 hrem_lt hptr ⟨w, hw_lt, hw_val, hdec, ha_w, hc_w⟩ hwf
  obtain ⟨s1, cy1, r1, hcy1, hpc1, hreg1, hmem1, h288_1, h296_1, h264_1, h272_1⟩ :=
    aeps_dispatch_op ctx hptr (hptr_ok ptr hptr) hw_lt hrem_lt hpc hinv.2.2.2.2.1 h288 h296 hw_val
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 48 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; have := ctx.hL30; nlinarith
  have hmem1_aeps : MemExcept s s1 (AepsMod bBase mBase nBase eBase euBuf k L sb tb) :=
    hmem1.mono fun addr ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (by rcases ha with rfl|rfl|rfl|rfl <;> exact ⟨⟨by omega, by omega⟩, by omega⟩))))))
  have hB1 : readB s1 bBase k = readB s bBase k := by
    funext r col
    change (rdW s1 _).toInt = (rdW s _).toInt
    have hlt := bAddr_le_end_en (bBase := bBase) r.isLt col.isLt
    have hdisj := ctx.hb_hdr
    rw [hmem1 _ (by have := ctx.hb.lt_pow64; omega) (fun h => by
      rcases h with h|h|h|h <;> rcases hdisj with h1|h2 <;> omega)]
  have hinv1 : AepsInv ctx s1 := by
    refine ⟨(hreg1 .x8 (by simp [IsCalleeSaved]) (by decide)).trans hinv.1,
      (hreg1 .x9 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.1,
      (hreg1 .x18 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.1,
      (hreg1 .x19 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.1,
      (hreg1 .x21 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.1,
      (hreg1 .x22 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.1,
      (hreg1 .x23 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.1,
      (hreg1 .x24 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.1,
      (hreg1 .x25 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.1,
      (hreg1 .x26 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.1,
      (hreg1 .x27 (by simp [IsCalleeSaved]) (by decide)).trans hinv.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hmem1 _ (by omega) (fun h => by rcases h with h|h|h|h <;> omega)]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hmem1 _ (by omega) (fun h => by rcases h with h|h|h|h <;> omega)]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [← getS_congr (s := s1) (s' := s) fun l hl => (hmem1 _ (by have := ctx.hL30; omega) (fun h => by
          rcases h with h|h|h|h <;> rcases ctx.htb_hdr with h1|h2 <;> have := ctx.hL30 <;> omega)).symm]
         exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [← getS_congr (s := s1) (s' := s) fun l hl => (hmem1 _ (by have := ctx.hL30; omega) (fun h => by
          rcases h with h|h|h|h <;> rcases ctx.htb_hdr with h1|h2 <;> have := ctx.hL30 <;> omega)).symm]
         exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [← getS_congr (s := s1) (s' := s) fun l hl => (hmem1 _ (by have := ctx.hL30; omega) (fun h => by
          rcases h with h|h|h|h <;> rcases ctx.htb_hdr with h1|h2 <;> have := ctx.hL30 <;> omega)).symm]
         exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun off ho => by
        rw [hmem1 _ (by have := ctx.hdata_ok.lt_pow64; unfold dataLen at ho this; omega) (fun h => by
          have hno := ctx.hdata_disj (dataBase + off) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (by rcases h with h|h|h|h <;> exact ⟨⟨by omega, by omega⟩, by omega⟩)))))))
          dsimp only [InRange, dataLen] at hno ho; omega)]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 off ho,
      by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hB1]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  rw [hdec] at hpc1
  rw [ha_w] at h264_1; rw [hc_w] at h272_1
  cases op with
  | lll a c =>
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hinvf, hphf, h288f, h296f, hopf⟩ :=
      hlll s1 a c ptr rest hwf.1 hwf.2 hpc1 hinv1 (by rw [hB1]; exact hphase) h264_1 h272_1 h288_1 h296_1
    refine ⟨sf, (r1.thenDo rf).mono (by simp only [cAepsOp]; omega) (by simp only [cAepsOp]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hreg1 r hr h1), hmem1_aeps.trans hmemf,
      hinvf, hphf, h288f, h296f, by rw [← hB1]; exact hopf⟩
  | primalSvp a c =>
    obtain ⟨sf, rf, hpcf, hregf, hmemf, hinvf, hphf, h288f, h296f, hopf⟩ :=
      hprimal s1 a c ptr rest hwf.1 hwf.2.1 hwf.2.2 hpc1 hinv1 (by rw [hB1]; exact hphase) h264_1 h272_1 h288_1 h296_1
    refine ⟨sf, (r1.thenDo rf).mono (by simp only [cAepsOp]; omega) (by simp only [cAepsOp]; omega),
      hpcf, fun r hr h1 => (hregf r hr h1).trans (hreg1 r hr h1), hmem1_aeps.trans hmemf,
      hinvf, hphf, h288f, h296f, by rw [← hB1]; exact hopf⟩
  | dualSvp a c =>
    exact False.elim (hdual s1 a c ptr rest hwf.1 hwf.2.1 hwf.2.2 hpc1 hinv1 (by rw [hB1]; exact hphase))

end PhasedDispatch

section Dim33PhasedClosure

/-- Phased `.lll a c` step handler for `ops29..ops33`. -/
theorem aeps_lll_step_dim33 {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : ℕ}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (s : State) (a c ptr : ℕ) (rest : List AepsOp)
    (hac : a < c) (hck : c ≤ k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_lll))
    (hinv : AepsInv ctx s)
    (hphase : AepsPhaseInv (.lll a c :: rest) (readB s bBase k))
    (h264 : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272 : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (h288 : rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8))
    (h296 : rdW s (sb + 296) = BitVec.ofNat 64 rest.length) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (7 + cBlockLLL k L) (7 + cBlockLLL k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      AepsPhaseInv rest (readB sf bBase k) ∧
      rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
      rdW sf (sb + 296) = BitVec.ofNat 64 rest.length ∧
      OpSpec k hermiteR (.lll a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  obtain ⟨tr, htok, hbi⟩ := hphase
  have hk33 := ctx.hk33
  have htrk : tr.k = k := hbi.hk
  dsimp only [trackOpsOk] at htok
  cases hst : stepTrack tr (.lll a c) with
  | none => rw [hst] at htok; simp at htok
  | some tr' =>
    rw [hst] at htok
    -- Extract preconditions from `stepTrack tr (.lll a c) = some tr'`:
    have hpre_ok : a < c ∧ c ≤ tr.k ∧ a ≤ tr.redEnd := by
      dsimp only [stepTrack] at hst
      by_contra hneg
      have hb : (decide (a < c) && decide (c ≤ tr.k) && decide (a ≤ tr.redEnd)) = false :=
        Bool.eq_false_iff.mpr fun h => hneg (by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩)
      rw [hb] at hst; simp only [Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
    have hM_le : (33 : ℚ) * (2 : ℚ) ^ 50 ≤ (2 : ℚ) ^ 59 := by norm_num
    -- Helper: for any `B` unimodularly equivalent to `B0 := readB s bBase k` on `[a, c)` when `a > 0`,
    -- `gsSqQ B0 l ≤ (50/37)^(lllMa tr a c l) * gsSqQ B a` for all `l < a`!
    have hMa_bound : ∀ (ha_pos : 0 < a) (hinit : tr.initialized = true)
        (hdirty_ok : match tr.dirty with | .clean => true | .primal p cp => p + 1 == a && cp == c | .stale _ => false)
        (B : Fin k → Fin k → ℤ) (hdetB : (Matrix.of B).det ≠ 0),
        UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of B)ᵀ a c →
        ∀ l (hla : l < a),
          gsSqQ (readB s bBase k) l (by omega) ≤
            ((50 : ℚ) / 37) ^ (lllMa tr a c l) * gsSqQ B a (by omega) := by
      intro ha_pos hinit hdirty_ok B hdetB hunim l hla
      have hse_le : tr.getSe (a - 1) ≤ k := by
        by_cases hgt : a - 1 < tr.getSe (a - 1)
        · exact (hbi.hse hinit (a - 1) (by omega) hgt).1
        · omega
      have hmin_se : a < tr.getSe (a - 1) → SvpMinAt (readB s bBase k) (a - 1) (tr.getSe (a - 1)) :=
        fun hgt => (hbi.hse hinit (a - 1) (by omega) (by omega)).2
      rcases gsSqQ_ge_of_unimod_svp hbi.hdet hdetB (by omega) hac hck hse_le hunim hmin_se with
        ⟨hase, hgs_m1⟩ | ⟨t, ht1, ht2, hgs_t⟩
      · have hle_base : (if l == a - 1 then 0 else tr.getM l (a - 1)) + 1 ≤ lllMa tr a c l := by
          unfold lllMa; dsimp only; rw [if_pos hase]; exact Nat.le_max_left _ _
        have hgs_l_m1 : gsSqQ (readB s bBase k) l (by omega) ≤
            ((50 : ℚ) / 37) ^ (if l == a - 1 then 0 else tr.getM l (a - 1)) * gsSqQ (readB s bBase k) (a - 1) (by omega) := by
          by_cases heq : l = a - 1
          · subst heq; simp
          · rw [if_neg (by simp [heq])]
            refine hbi.hM hinit l (a - 1) (by omega) (by omega) ?_
            cases hd : tr.dirty with
            | clean => trivial
            | primal p cp => rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok; omega
            | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
        have hpow : ((50 : ℚ) / 37) ^ ((if l == a - 1 then 0 else tr.getM l (a - 1)) + 1) ≤
            ((50 : ℚ) / 37) ^ (lllMa tr a c l) := pow_le_pow_right₀ (by norm_num) hle_base
        calc gsSqQ (readB s bBase k) l (by omega)
            ≤ ((50 : ℚ) / 37) ^ (if l == a - 1 then 0 else tr.getM l (a - 1)) * gsSqQ (readB s bBase k) (a - 1) (by omega) := hgs_l_m1
          _ ≤ ((50 : ℚ) / 37) ^ (if l == a - 1 then 0 else tr.getM l (a - 1)) * (((50 : ℚ) / 37) * gsSqQ B a (by omega)) :=
                mul_le_mul_of_nonneg_left hgs_m1 (by positivity)
          _ = ((50 : ℚ) / 37) ^ ((if l == a - 1 then 0 else tr.getM l (a - 1)) + 1) * gsSqQ B a (by omega) := by
                rw [pow_succ]; ring
          _ ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) * gsSqQ B a (by omega) :=
                mul_le_mul_of_nonneg_right hpow (gsSqQ_pos B hdetB (by omega)).le
      · have hle_t : tr.getM l t ≤ lllMa tr a c l := by
          unfold lllMa
          exact (le_maxRange (fun u => tr.getM l u) ht1 ht2).trans (Nat.le_max_right _ _)
        have hgs_lt : gsSqQ (readB s bBase k) l (by omega) ≤ ((50 : ℚ) / 37) ^ (tr.getM l t) * gsSqQ (readB s bBase k) t (by omega) := by
          refine hbi.hM hinit l t (by omega) (by omega) ?_
          cases hd : tr.dirty with
          | clean => trivial
          | primal p cp =>
            rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok
            obtain ⟨hp1a, hcpc⟩ := hdirty_ok
            have hsep : tr.getSe (a - 1) = c := by rw [show a - 1 = p by omega, ← hcpc]; exact hbi.hdirty_se p cp hd
            have := le_max_right a (tr.getSe (a - 1))
            omega
          | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
        have hpow : ((50 : ℚ) / 37) ^ (tr.getM l t) ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) :=
          pow_le_pow_right₀ (by norm_num) hle_t
        calc gsSqQ (readB s bBase k) l (by omega)
            ≤ ((50 : ℚ) / 37) ^ (tr.getM l t) * gsSqQ (readB s bBase k) t (by omega) := hgs_lt
          _ ≤ ((50 : ℚ) / 37) ^ (tr.getM l t) * gsSqQ B a (by omega) :=
                mul_le_mul_of_nonneg_left hgs_t (by positivity)
          _ ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) * gsSqQ B a (by omega) :=
                mul_le_mul_of_nonneg_right hpow (gsSqQ_pos B hdetB (by omega)).le
    -- Invoke `aeps_op_lll_gen` with `M_gs = 33 * 2^50`:
    obtain ⟨sf, rsf, hpcf, hcs, hmem, hinvf, h288f, h296f, hredf, hlovf, _, _, hrows_out, hopspec, hgsf, hgswinf⟩ :=
      aeps_op_lll_gen (M_gs := (33 : ℚ) * (2 : ℚ) ^ 50) (by norm_num) hM_le ctx hac hck hpc hinv hbi.hgs h264 h272
        (fun r hr l hl => hbi.hred r (by omega) (by omega) l hl)
        (fun B i hi _ hunim hdetB hgsB _ hpre_out hrow_src hredB hlovB _ => by
          have hik : i < k := by omega
          have hgs0B : (1 : ℚ) ≤ gsSqQ B 0 (by omega) := by
            have h1 : (1 : ℤ) ≤ bD (gramMat B) 1 := bD_gram_pos B hdetB (by omega)
            have h1Q : (1 : ℚ) ≤ (bD (gramMat B) 1 : ℚ) := by exact_mod_cast h1
            rw [gsSqQ_eq_bD_div B hdetB (by omega), bD_zero]; simpa using h1Q
          by_cases ha0 : a = 0
          · subst ha0
            have hdirty_ok : match tr.dirty with | .clean => true | .primal p _ => c ≤ p + 1 | .stale b => c ≤ b := by
              dsimp only [stepTrack] at hst
              simp only [hpre_ok.1, hpre_ok.2.1, hpre_ok.2.2, decide_true, Bool.and_self, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hst
              by_contra hneg
              cases hd : tr.dirty with
              | clean => simp [hd] at hneg
              | primal p cp =>
                rw [hd] at hneg hst
                have hbf : decide (c ≤ p + 1) = false := decide_eq_false (by simpa using hneg)
                simp only [hbf, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
              | stale b =>
                rw [hd] at hneg hst
                have hbf : decide (c ≤ b) = false := decide_eq_false (by simpa using hneg)
                simp only [hbf, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
            have hrow_i : rowSqQ B i hik ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
              rcases hrow_src i hik (Nat.zero_le i) hi with hle | heq
              · have hc32 : ((c - 1 : ℕ) : ℚ) ≤ 32 := by exact_mod_cast (by omega : c - 1 ≤ 32)
                have hfac : (1 + ((c - 1 : ℕ) : ℚ) / 4) ≤ 9 := by linarith
                exact hle.trans (mul_le_mul_of_nonneg_right hfac (by norm_num))
              · have hrow_eq : rowSqQ B i hik = rowSqQ (readB s bBase k) i hik := by
                  rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun col _ => by rw [heq col]
                rw [hrow_eq]
                refine hbi.hrow_clean i hik ?_
                cases hd : tr.dirty with
                | clean => trivial
                | primal p cp =>
                  rw [hd] at hdirty_ok; simp only [decide_eq_true_eq] at hdirty_ok; omega
                | stale b =>
                  rw [hd] at hdirty_ok; simp only [decide_eq_true_eq] at hdirty_ok; omega
            exact aeps_hwin_a0_primal B hdetB (by omega) hik hgsB hrow_i hgs0B
              (fun l j hlj hji => lovasz_chain_of_minorB B hdetB (Nat.zero_le l) hlj.le (by omega)
                (fun t ht1 ht2 => by
                  have h1 := hredB t (by omega) (t - 1) (by omega)
                  rwa [show t - 1 + 1 = t by omega] at h1)
                (fun t ht1 ht2 => hlovB t (by omega) (by omega)))
          · have ha_pos : 0 < a := by omega
            have hstep_pos : tr.initialized = true ∧
                (match tr.dirty with | .clean => true | .primal p cp => p + 1 == a && cp == c | .stale _ => false) ∧
                lllGap tr a c ≤ mgCapPrimal (c - 1) ∧ c - 1 ≤ 31 := by
              dsimp only [stepTrack] at hst
              simp only [hpre_ok.1, hpre_ok.2.1, hpre_ok.2.2, decide_true, Bool.and_self, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, beq_false_of_ne ha0] at hst
              cases hi_init : tr.initialized with
              | false => simp only [hi_init, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
              | true =>
                simp only [hi_init, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
                cases hd : tr.dirty with
                | stale b => simp only [hd, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
                | clean =>
                  simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
                  by_contra hneg
                  have hbf : (decide (lllGap tr a c ≤ mgCapPrimal (c - 1)) && decide (c - 1 ≤ 31)) = false :=
                    Bool.eq_false_iff.mpr fun h => hneg (by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                      exact ⟨rfl, rfl, h.1, h.2⟩)
                  simp only [hbf, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
                | primal p cp =>
                  simp only [hd] at hst
                  cases hpc_ok : (p + 1 == a && cp == c) with
                  | false => simp only [hpc_ok, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
                  | true =>
                    simp only [hpc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
                    by_contra hneg
                    have hbf : (decide (lllGap tr a c ≤ mgCapPrimal (c - 1)) && decide (c - 1 ≤ 31)) = false :=
                      Bool.eq_false_iff.mpr fun h => hneg (by
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                        exact ⟨rfl, hpc_ok, h.1, h.2⟩)
                    simp only [hbf, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
            obtain ⟨hinit, hdirty_ok, hgap_le, hc31⟩ := hstep_pos
            -- Pairwise ratio bound for `BASIS-W` on `[0, i)` with `gap := lllGap tr a c`:
            have hratioB : ∀ l j (hlj : l < j) (hji : j < i),
                gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (lllGap tr a c + (j - l)) * gsSqQ B j (by omega) := by
              intro l j hlj hji
              have hpreB : ∀ r (hr : r < a), B ⟨r, by omega⟩ = readB s bBase k ⟨r, by omega⟩ :=
                fun r hr => funext (hpre_out ⟨r, by omega⟩ (Or.inl hr))
              have hgs_pre_eq : ∀ r (hr : r < a), gsSqQ B r (by omega) = gsSqQ (readB s bBase k) r (by omega) :=
                fun r hr => by unfold gsSqQ; rw [bStar_eq_of_prefix_eq (readB s bBase k) B (by omega) hpreB r hr]
              by_cases hja : j < a
              · rw [hgs_pre_eq l (by omega), hgs_pre_eq j hja]
                have hMlj : gsSqQ (readB s bBase k) l (by omega) ≤ ((50 : ℚ) / 37) ^ (tr.getM l j) * gsSqQ (readB s bBase k) j (by omega) := by
                  refine hbi.hM hinit l j hlj (by omega) ?_
                  cases hd : tr.dirty with
                  | clean => trivial
                  | primal p cp => rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok; omega
                  | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
                have hle_gap : tr.getM l j ≤ lllGap tr a c + (j - l) := by
                  have h1 : tr.getM l j - (j - l) ≤ lllGap tr a c := by
                    unfold lllGap
                    exact ((le_maxRange (fun j' => tr.getM l j' - (j' - l)) (by omega) hja).trans
                      (le_maxRange (fun l' => maxRange (l' + 1) a fun j' => tr.getM l' j' - (j' - l')) (Nat.zero_le l) (by omega))).trans
                      (Nat.le_max_left _ _)
                  omega
                have hpow : ((50 : ℚ) / 37) ^ (tr.getM l j) ≤ ((50 : ℚ) / 37) ^ (lllGap tr a c + (j - l)) :=
                  pow_le_pow_right₀ (by norm_num) hle_gap
                exact hMlj.trans (mul_le_mul_of_nonneg_right hpow (gsSqQ_pos (readB s bBase k) hbi.hdet (by omega)).le)
              · by_cases hla : l < a
                · rw [hgs_pre_eq l hla]
                  have h1 := hMa_bound ha_pos hinit hdirty_ok B hdetB hunim l hla
                  have h2 := lovasz_chain_of_minorB B hdetB (a := a) le_rfl (by omega : a ≤ j) (by omega)
                    (fun t ht1 ht2 => by
                      have hr := hredB t (by omega) (t - 1) (by omega)
                      rwa [show t - 1 + 1 = t by omega] at hr)
                    (fun t ht1 ht2 => hlovB t ht1 (by omega))
                  have hle_gap : lllMa tr a c l + (j - a) ≤ lllGap tr a c + (j - l) := by
                    have h1' : lllMa tr a c l - (a - l) ≤ lllGap tr a c := by
                      unfold lllGap
                      exact (le_maxRange (fun l' => lllMa tr a c l' - (a - l')) (Nat.zero_le l) hla).trans (Nat.le_max_right _ _)
                    omega
                  have hpow : ((50 : ℚ) / 37) ^ (lllMa tr a c l + (j - a)) ≤ ((50 : ℚ) / 37) ^ (lllGap tr a c + (j - l)) :=
                    pow_le_pow_right₀ (by norm_num) hle_gap
                  calc gsSqQ (readB s bBase k) l (by omega)
                      ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) * gsSqQ B a (by omega) := h1
                    _ ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) * (((50 : ℚ) / 37) ^ (j - a) * gsSqQ B j (by omega)) :=
                          mul_le_mul_of_nonneg_left h2 (by positivity)
                    _ = ((50 : ℚ) / 37) ^ (lllMa tr a c l + (j - a)) * gsSqQ B j (by omega) := by rw [pow_add]; ring
                    _ ≤ ((50 : ℚ) / 37) ^ (lllGap tr a c + (j - l)) * gsSqQ B j (by omega) :=
                          mul_le_mul_of_nonneg_right hpow (gsSqQ_pos B hdetB (by omega)).le
                · have h2 := lovasz_chain_of_minorB B hdetB (a := a) (by omega) hlj.le (by omega)
                    (fun t ht1 ht2 => by
                      have hr := hredB t (by omega) (t - 1) (by omega)
                      rwa [show t - 1 + 1 = t by omega] at hr)
                    (fun t ht1 ht2 => hlovB t ht1 (by omega))
                  have hpow : ((50 : ℚ) / 37) ^ (j - l) ≤ ((50 : ℚ) / 37) ^ (lllGap tr a c + (j - l)) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  exact h2.trans (mul_le_mul_of_nonneg_right hpow (gsSqQ_pos B hdetB (by omega)).le)
            -- Case split on whether row `i` is clean or untouched-dirty:
            by_cases hi_lt_a : i < a
            · have hrow_i : rowSqQ B i hik ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
                have hrow_eq : rowSqQ B i hik = rowSqQ (readB s bBase k) i hik := by
                  rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
                  exact Finset.sum_congr rfl fun col _ => by rw [hpre_out ⟨i, hik⟩ (Or.inl hi_lt_a) col]
                rw [hrow_eq]; refine hbi.hrow_clean i hik ?_
                cases hd : tr.dirty with
                | clean => trivial
                | primal p cp =>
                  rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok; omega
                | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
              exact aeps_hwin_of_mgCapPrimal B hdetB (by omega) hik (by omega) hc31 hgap_le hgsB hrow_i hgs0B hratioB
            · rcases hrow_src i hik (by omega) hi with hle | heq
              · have hrow_i : rowSqQ B i hik ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
                  have hc32 : ((c - 1 : ℕ) : ℚ) ≤ 32 := by exact_mod_cast (by omega : c - 1 ≤ 32)
                  have hfac : (1 + ((c - 1 : ℕ) : ℚ) / 4) ≤ 9 := by linarith
                  exact hle.trans (mul_le_mul_of_nonneg_right hfac (by norm_num))
                exact aeps_hwin_of_mgCapPrimal B hdetB (by omega) hik (by omega) hc31 hgap_le hgsB hrow_i hgs0B hratioB
              · cases hd : tr.dirty with
                | clean =>
                  have hrow_i : rowSqQ B i hik ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
                    have hrow_eq : rowSqQ B i hik = rowSqQ (readB s bBase k) i hik := by
                      rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun col _ => by rw [heq col]
                    rw [hrow_eq]; exact hbi.hrow_clean i hik (by simp [hd])
                  exact aeps_hwin_of_mgCapPrimal B hdetB (by omega) hik (by omega) hc31 hgap_le hgsB hrow_i hgs0B hratioB
                | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
                | primal p cp =>
                  rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok
                  obtain ⟨hp1a, hcpc⟩ := hdirty_ok
                  subst hcpc
                  have hwit := hbi.hdirty p cp hd
                  obtain ⟨B_orig, x, hdet0, hpre_orig, hμ0, hlov0, hpr0, hrow_orig, hgs_p_ge, hdecomp⟩ := hwit.wit
                  rcases hdecomp i (by omega) hi with hsame_i | hsame_m1 | ⟨v, u, g_cur, g_prev, v_i, ⟨t0, ht0_ico, hxt0⟩, hgc_pos, hgp_pos, hv_bnd, hu_bnd, hrow_v, hvi⟩
                  · have hrow_i : rowSqQ B i hik ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
                      have hrow_eq : rowSqQ B i hik = rowSqQ B_orig i hik := by
                        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun col _ => by rw [heq col, congrFun hsame_i col]
                      rw [hrow_eq]; exact hrow_orig i hi
                    exact aeps_hwin_of_mgCapPrimal B hdetB (by omega) hik (by omega) hc31 hgap_le hgsB hrow_i hgs0B hratioB
                  · have hrow_i : rowSqQ B i hik ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
                      have hrow_eq : rowSqQ B i hik = rowSqQ B_orig (i - 1) (by omega) := by
                        rw [rowSqQ_eq_sum, rowSqQ_eq_sum]; exact Finset.sum_congr rfl fun col _ => by rw [heq col, congrFun hsame_m1 col]
                      rw [hrow_eq]; exact hrow_orig (i - 1) (by omega)
                    exact aeps_hwin_of_mgCapPrimal B hdetB (by omega) hik (by omega) hc31 hgap_le hgsB hrow_i hgs0B hratioB
                  · right
                    let S := (Finset.Ico i cp).filter (fun t => x t ≠ 0)
                    have hSne : S.Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0_ico, hxt0⟩⟩
                    let t_max := S.max' hSne
                    have htm_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
                    have hitm : i ≤ t_max := (Finset.mem_Ico.mp htm_mem.1).1
                    have htmc : t_max < cp := (Finset.mem_Ico.mp htm_mem.1).2
                    have hxtm_nz : x t_max ≠ 0 := htm_mem.2
                    have hx_gt : ∀ s', t_max < s' → s' < cp → x s' = 0 := by
                      intro s' hs1 hs2; by_contra hnz
                      have hle := Finset.le_max' S s' (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs2⟩, hnz⟩)
                      omega
                    have hpreB_p : ∀ r (hr : r < p), B ⟨r, by omega⟩ = B_orig ⟨r, by omega⟩ := fun r hr =>
                      (funext (hpre_out ⟨r, by omega⟩ (Or.inl (by dsimp only; omega)))).trans (hpre_orig r hr)
                    have hgs_p_eq : gsSqQ B p (by omega) = gsSqQ (readB s bBase k) p (by omega) := by
                      have hpreB_a : ∀ r (hr : r < a), B ⟨r, by omega⟩ = readB s bBase k ⟨r, by omega⟩ :=
                        fun r hr => funext (hpre_out ⟨r, by omega⟩ (Or.inl hr))
                      unfold gsSqQ; rw [bStar_eq_of_prefix_eq (readB s bBase k) B (by omega) hpreB_a p (by omega)]
                    have hgs_lo : ∀ l (hpl : p ≤ l) (hli : l < i),
                        ((37 : ℚ) / 50) ^ (l - p) * gsSqQ B_orig t_max (by omega) ≤ gsSqQ B l (by omega) := by
                      intro l hpl hli
                      have hgp_ge := hgs_p_ge t_max (by omega) htmc hxtm_nz hx_gt
                      by_cases hlp : l = p
                      · subst hlp; rw [Nat.sub_self, pow_zero, one_mul, hgs_p_eq]; exact hgp_ge
                      · have hal : a ≤ l := by omega
                        have hsvp_a : gsSqQ (readB s bBase k) p (by omega) ≤ ((50 : ℚ) / 37) * gsSqQ B a (by omega) := by
                          rcases gsSqQ_ge_of_unimod_svp (a := a) (c := cp) (se := cp) hbi.hdet hdetB
                              (by omega) hac hck hck hunim (fun _ => by rw [show a - 1 = p by omega]; exact hwit.hsvp) with
                            ⟨_, hle⟩ | ⟨t, ht1, ht2, _⟩
                          · simpa only [show a - 1 = p by omega] using hle
                          · have := le_max_right a cp; omega
                        have hlov_al := lovasz_chain_of_minorB B hdetB (a := a) le_rfl hal (by omega)
                          (fun t ht1 ht2 => by
                            have hr := hredB t (by omega) (t - 1) (by omega)
                            rwa [show t - 1 + 1 = t by omega] at hr)
                          (fun t ht1 ht2 => hlovB t ht1 (by omega))
                        have hmul_p : gsSqQ B_orig t_max (by omega) ≤ ((50 : ℚ) / 37) ^ (l - p) * gsSqQ B l (by omega) := by
                          have hpow : ((50 : ℚ) / 37) * ((50 : ℚ) / 37) ^ (l - a) = ((50 : ℚ) / 37) ^ (l - p) := by
                            rw [← pow_succ', show l - a + 1 = l - p by omega]
                          calc gsSqQ B_orig t_max (by omega)
                              ≤ gsSqQ (readB s bBase k) p (by omega) := hgp_ge
                            _ ≤ ((50 : ℚ) / 37) * gsSqQ B a (by omega) := hsvp_a
                            _ ≤ ((50 : ℚ) / 37) * (((50 : ℚ) / 37) ^ (l - a) * gsSqQ B l (by omega)) :=
                                  mul_le_mul_of_nonneg_left hlov_al (by norm_num)
                            _ = ((50 : ℚ) / 37) ^ (l - p) * gsSqQ B l (by omega) := by rw [← mul_assoc, hpow]
                        have hcancel : ((37 : ℚ) / 50) ^ (l - p) * ((50 : ℚ) / 37) ^ (l - p) = 1 := by
                          rw [← mul_pow]; norm_num
                        have h2 := mul_le_mul_of_nonneg_left hmul_p (pow_nonneg (by norm_num : (0 : ℚ) ≤ 37 / 50) (l - p))
                        calc ((37 : ℚ) / 50) ^ (l - p) * gsSqQ B_orig t_max (by omega)
                            ≤ ((37 : ℚ) / 50) ^ (l - p) * (((50 : ℚ) / 37) ^ (l - p) * gsSqQ B l (by omega)) := h2
                          _ = (((37 : ℚ) / 50) ^ (l - p) * ((50 : ℚ) / 37) ^ (l - p)) * gsSqQ B l (by omega) := by ring
                          _ = gsSqQ B l (by omega) := by rw [hcancel, one_mul]
                    exact primal_row_decomp_srRowDirectCert B_orig B hdet0 hdetB (by omega) hi hck hitm htmc
                      hwit.hwin_ok hpreB_p hμ0 hlov0 x hxtm_nz hpr0 v u g_cur g_prev v_i hgc_pos hgp_pos
                      hv_bnd hu_bnd (fun col => by rw [heq col, hrow_v col]) hvi hgs_lo)
    -- Now reconstruct `BasisPhaseInv tr' (readB sf bBase k)`!
    refine ⟨sf, rsf.mono (by omega) (by omega), hpcf, hcs, hmem, hinvf, ⟨tr', htok, ?_⟩, h288f.trans h288, h296f.trans h296, hopspec⟩
    have hunim_sf : UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c := hopspec.1
    have hdet_sf : (Matrix.of (readB sf bBase k)).det ≠ 0 := hinvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hgs_out_sf : ∀ t (ht : t < k), (t < a ∨ c ≤ t) → gsSqQ (readB sf bBase k) t ht = gsSqQ (readB s bBase k) t ht :=
      fun t ht hout => gsSqQ_eq_of_unimod_out hbi.hdet hdet_sf ht hout hunim_sf
    by_cases ha0 : a = 0
    · subst ha0
      have htr'_eq : tr' = { tr with
          initialized := tr.initialized || (c == tr.k)
          M := List.ofFn fun (l : Fin tr.k) => List.ofFn fun (j : Fin tr.k) =>
            if l.val < c && l.val < j.val && j.val < c then j.val - l.val
            else if l.val < c && c ≤ j.val then maxRange 0 c (fun s' => tr.getM s' j.val)
            else tr.getM l.val j.val
          svpEnd := List.replicate tr.k 0
          redEnd := c
          dirty := match tr.dirty with
            | .clean => .clean
            | .primal p cp => if cp ≤ c then .clean else .stale (Nat.min c (p + 1))
            | .stale b => .stale (Nat.min c b)
          lastLll := some (0, c) } := by
        dsimp only [stepTrack] at hst
        simp only [hpre_ok.1, hpre_ok.2.1, hpre_ok.2.2, decide_true, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hst
        cases hd : tr.dirty with
        | clean =>
          simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
          exact hst.symm
        | primal p cp =>
          simp only [hd] at hst
          cases hle : decide (c ≤ p + 1) with
          | false => simp only [hle, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
          | true =>
            simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
            exact hst.symm
        | stale b =>
          simp only [hd] at hst
          cases hle : decide (c ≤ b) with
          | false => simp only [hle, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
          | true =>
            simp only [hle, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
            exact hst.symm
      subst htr'_eq
      refine
        { hk := htrk
          hdet := hdet_sf
          hgs := hgsf
          hrow_clean := fun r hr hcl => by
            by_cases hrc : r < c
            · have hsr := rowSqQ_le_of_size_red (readB sf bBase k) hdet_sf (by norm_num) hgsf hr (hredf r hrc)
              have hr32 : (r : ℚ) ≤ 32 := by exact_mod_cast (by omega : r ≤ 32)
              have hfac : (1 + (r : ℚ) / 4) ≤ 9 := by linarith
              exact hsr.trans (mul_le_mul_of_nonneg_right hfac (by norm_num))
            · have hrow_eq : rowSqQ (readB sf bBase k) r hr = rowSqQ (readB s bBase k) r hr := by
                rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
                exact Finset.sum_congr rfl fun col _ => by rw [hrows_out ⟨r, hr⟩ (Or.inr (by dsimp only; omega)) col]
              rw [hrow_eq]; refine hbi.hrow_clean r hr ?_
              cases hd : tr.dirty with
              | clean => trivial
              | primal p cp =>
                rw [hd] at hcl; dsimp only at hcl
                by_cases hle : cp ≤ c
                · omega
                · rw [if_neg hle] at hcl
                  have hle1 : c.min (p + 1) ≤ c := Nat.min_le_left c (p + 1)
                  have hle2 : c.min (p + 1) ≤ p + 1 := Nat.min_le_right c (p + 1)
                  omega
              | stale b =>
                rw [hd] at hcl
                have hle1 : c.min b ≤ c := Nat.min_le_left c b
                have hle2 : c.min b ≤ b := Nat.min_le_right c b
                omega
          hred := fun r hr _ l hl => hredf r hr l hl
          hM := fun hinit' l j hlj hjk hcl_j => by
            have hgetM : ({ tr with
                initialized := tr.initialized || (c == tr.k)
                M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                  if l'.val < c && l'.val < j'.val && j'.val < c then j'.val - l'.val
                  else if l'.val < c && c ≤ j'.val then maxRange 0 c (fun s' => tr.getM s' j'.val)
                  else tr.getM l'.val j'.val
                svpEnd := List.replicate tr.k 0
                redEnd := c
                dirty := match tr.dirty with
                  | .clean => .clean
                  | .primal p cp => if cp ≤ c then .clean else .stale (Nat.min c (p + 1))
                  | .stale b => .stale (Nat.min c b)
                lastLll := some (0, c) } : PhaseTrack).getM l j =
                if l < c && l < j && j < c then j - l
                else if l < c && c ≤ j then maxRange 0 c (fun s' => tr.getM s' j)
                else tr.getM l j := by
              unfold PhaseTrack.getM; simp [htrk, show l < k by omega, hjk]
            rw [hgetM]
            by_cases hjc : j < c
            · have hlc : l < c := by omega
              simp only [hlc, hlj, hjc, decide_true, Bool.and_self, ↓reduceIte]
              exact lovasz_chain_of_minorB (readB sf bBase k) hdet_sf (Nat.zero_le l) hlj.le hjc
                (fun t ht1 ht2 => by have h1 := hredf t (by omega) (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at h1)
                (fun t ht1 ht2 => hlovf t (by omega) (by omega))
            · have htr_init : tr.initialized = true := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hinit'
                rcases hinit' with h | h
                · exact h
                · omega
              have hcl_j_old : match tr.dirty with | .clean => True | .primal p cp => ¬(p < j ∧ j < cp) | .stale b => j < b := by
                cases hd : tr.dirty with
                | clean => trivial
                | primal p cp =>
                  rw [hd] at hcl_j; dsimp only at hcl_j
                  by_cases hle : cp ≤ c
                  · omega
                  · rw [if_neg hle] at hcl_j
                    have hle1 : c.min (p + 1) ≤ c := Nat.min_le_left c (p + 1)
                    have hle2 : c.min (p + 1) ≤ p + 1 := Nat.min_le_right c (p + 1)
                    omega
                | stale b =>
                  rw [hd] at hcl_j
                  have hle1 : c.min b ≤ c := Nat.min_le_left c b
                  have hle2 : c.min b ≤ b := Nat.min_le_right c b
                  omega
              rw [hgs_out_sf j hjk (Or.inr (by omega))]
              by_cases hlc : l < c
              · simp only [hlc, hlj, hjc, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  show c ≤ j by omega, Bool.and_self]
                exact hgswinf (((50 : ℚ) / 37) ^ (maxRange 0 c (fun s' => tr.getM s' j)) * gsSqQ (readB s bBase k) j hjk)
                  (fun u hu _ huc => (hbi.hM htr_init u j (by omega) hjk hcl_j_old).trans (mul_le_mul_of_nonneg_right
                    (pow_le_pow_right₀ (by norm_num) (le_maxRange (fun s' => tr.getM s' j) (Nat.zero_le u) huc))
                    (gsSqQ_pos (readB s bBase k) hbi.hdet hjk).le))
                  l (by omega) (Nat.zero_le l) hlc
              · simp only [hlc, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [hgs_out_sf l (by omega) (Or.inr (by omega))]
                exact hbi.hM htr_init l j hlj hjk hcl_j_old
          hse := fun _ p hpk hgt => by
            have h0 : ({ tr with
                initialized := tr.initialized || (c == tr.k)
                M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                  if l'.val < c && l'.val < j'.val && j'.val < c then j'.val - l'.val
                  else if l'.val < c && c ≤ j'.val then maxRange 0 c (fun s' => tr.getM s' j'.val)
                  else tr.getM l'.val j'.val
                svpEnd := List.replicate tr.k 0
                redEnd := c
                dirty := match tr.dirty with
                  | .clean => .clean
                  | .primal p cp => if cp ≤ c then .clean else .stale (Nat.min c (p + 1))
                  | .stale b => .stale (Nat.min c b)
                lastLll := some (0, c) } : PhaseTrack).getSe p = 0 := by
              unfold PhaseTrack.getSe; simp [htrk, hpk]
            rw [h0] at hgt; omega
          hdirty := fun p cp hdir => by
            dsimp only at hdir
            cases hd : tr.dirty with
            | clean => simp [hd] at hdir
            | primal p0 cp0 => rw [hd] at hdir; dsimp only at hdir; split_ifs at hdir <;> simp at hdir
            | stale b => rw [hd] at hdir; simp at hdir
          hdirty_se := fun p cp hdir => by
            dsimp only at hdir
            cases hd : tr.dirty with
            | clean => simp [hd] at hdir
            | primal p0 cp0 => rw [hd] at hdir; dsimp only at hdir; split_ifs at hdir <;> simp at hdir
            | stale b => rw [hd] at hdir; simp at hdir
          hlastLll := fun a0 c0 hll => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hll
            obtain ⟨rfl, rfl⟩ := hll
            exact ⟨hac, hck, hredf, hlovf, fun h _ => by omega⟩ }
    · -- `a > 0`:
      have ha_pos : 0 < a := by omega
      have htr'_step : tr.initialized = true ∧
          tr' = { tr with
            M := List.ofFn fun (l : Fin tr.k) => List.ofFn fun (j : Fin tr.k) =>
              if l.val < a && a ≤ j.val && j.val < c then lllMa tr a c l.val + (j.val - a)
              else if a ≤ l.val && l.val < j.val && j.val < c then j.val - l.val
              else if a ≤ l.val && l.val < c && c ≤ j.val then maxRange a c (fun s' => tr.getM s' j.val)
              else tr.getM l.val j.val
            svpEnd := List.ofFn fun (t : Fin tr.k) =>
              if a ≤ t.val && t.val < c then 0
              else if t.val < a && tr.getSe t.val < c then 0
              else if c ≤ t.val then 0
              else tr.getSe t.val
            redEnd := c
            dirty := .clean
            lastLll := some (a, c) } := by
        dsimp only [stepTrack] at hst
        simp only [hpre_ok.1, hpre_ok.2.1, hpre_ok.2.2, decide_true, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, beq_false_of_ne ha0] at hst
        cases hi_init : tr.initialized with
        | false => simp [hi_init] at hst
        | true =>
          simp only [hi_init, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
          cases hd : tr.dirty with
          | stale b => simp only [hd, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
          | clean =>
            simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
            cases hg_ok : (decide (lllGap tr a c ≤ mgCapPrimal (c - 1)) && decide (c - 1 ≤ 31)) with
            | false => simp only [hg_ok, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
            | true => simp only [hg_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; exact ⟨rfl, hst.symm⟩
          | primal p cp =>
            simp only [hd] at hst
            cases hpc_ok : (p + 1 == a && cp == c) with
            | false => simp only [hpc_ok, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
            | true =>
              simp only [hpc_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst
              cases hg_ok : (decide (lllGap tr a c ≤ mgCapPrimal (c - 1)) && decide (c - 1 ≤ 31)) with
              | false => simp only [hg_ok, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
              | true => simp only [hg_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst; exact ⟨rfl, hst.symm⟩
      obtain ⟨hinit, htr'_eq⟩ := htr'_step
      subst htr'_eq
      have hdirty_ok : match tr.dirty with | .clean => true | .primal p cp => p + 1 == a && cp == c | .stale _ => false := by
        dsimp only [stepTrack] at hst
        simp only [hpre_ok.1, hpre_ok.2.1, hpre_ok.2.2, decide_true, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, beq_false_of_ne ha0, hinit] at hst
        cases hd : tr.dirty with
        | clean => trivial
        | stale b => simp only [hd, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
        | primal p cp =>
          simp only [hd] at hst
          cases hpc_ok : (p + 1 == a && cp == c) with
          | true => exact hpc_ok
          | false => simp only [hpc_ok, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
      refine
        { hk := htrk
          hdet := hdet_sf
          hgs := hgsf
          hrow_clean := fun r hr _ => by
            by_cases hrc : a ≤ r ∧ r < c
            · have hsr := rowSqQ_le_of_size_red (readB sf bBase k) hdet_sf (by norm_num) hgsf hr (hredf r hrc.2)
              have hr32 : (r : ℚ) ≤ 32 := by exact_mod_cast (by omega : r ≤ 32)
              have hfac : (1 + (r : ℚ) / 4) ≤ 9 := by linarith
              exact hsr.trans (mul_le_mul_of_nonneg_right hfac (by norm_num))
            · have hrow_eq : rowSqQ (readB sf bBase k) r hr = rowSqQ (readB s bBase k) r hr := by
                rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
                exact Finset.sum_congr rfl fun col _ => by rw [hrows_out ⟨r, hr⟩ (by dsimp only; omega) col]
              rw [hrow_eq]; refine hbi.hrow_clean r hr ?_
              cases hd : tr.dirty with
              | clean => trivial
              | primal p cp =>
                rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok; omega
              | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
          hred := fun r hr _ l hl => hredf r hr l hl
          hM := fun _ l j hlj hjk _ => by
            have hgetM : ({ tr with
                M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                  if l'.val < a && a ≤ j'.val && j'.val < c then lllMa tr a c l'.val + (j'.val - a)
                  else if a ≤ l'.val && l'.val < j'.val && j'.val < c then j'.val - l'.val
                  else if a ≤ l'.val && l'.val < c && c ≤ j'.val then maxRange a c (fun s' => tr.getM s' j'.val)
                  else tr.getM l'.val j'.val
                svpEnd := List.ofFn fun (t : Fin tr.k) =>
                  if a ≤ t.val && t.val < c then 0
                  else if t.val < a && tr.getSe t.val < c then 0
                  else if c ≤ t.val then 0
                  else tr.getSe t.val
                redEnd := c
                dirty := .clean
                lastLll := some (a, c) } : PhaseTrack).getM l j =
                if l < a && a ≤ j && j < c then lllMa tr a c l + (j - a)
                else if a ≤ l && l < j && j < c then j - l
                else if a ≤ l && l < c && c ≤ j then maxRange a c (fun s' => tr.getM s' j)
                else tr.getM l j := by
              unfold PhaseTrack.getM; simp [htrk, show l < k by omega, hjk]
            rw [hgetM]
            by_cases h1 : l < a ∧ a ≤ j ∧ j < c
            · simp only [h1.1, h1.2.1, h1.2.2, decide_true, Bool.and_self, ↓reduceIte]
              rw [hgs_out_sf l (by omega) (Or.inl h1.1)]
              have hm1 := hMa_bound ha_pos hinit hdirty_ok (readB sf bBase k) hdet_sf hunim_sf l h1.1
              have hm2 := lovasz_chain_of_minorB (readB sf bBase k) hdet_sf (a := a) le_rfl h1.2.1 h1.2.2
                (fun t ht1 ht2 => by have hr := hredf t (by omega) (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at hr)
                (fun t ht1 ht2 => hlovf t ht1 (by omega))
              calc gsSqQ (readB s bBase k) l (by omega)
                  ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) * gsSqQ (readB sf bBase k) a (by omega) := hm1
                _ ≤ ((50 : ℚ) / 37) ^ (lllMa tr a c l) * (((50 : ℚ) / 37) ^ (j - a) * gsSqQ (readB sf bBase k) j hjk) :=
                      mul_le_mul_of_nonneg_left hm2 (by positivity)
                _ = ((50 : ℚ) / 37) ^ (lllMa tr a c l + (j - a)) * gsSqQ (readB sf bBase k) j hjk := by rw [pow_add]; ring
            · have hb1 : (decide (l < a) && decide (a ≤ j) && decide (j < c)) = false :=
                Bool.eq_false_iff.mpr fun h => h1 (by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩)
              rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : a ≤ l ∧ l < j ∧ j < c
              · simp only [h2.1, h2.2.1, h2.2.2, decide_true, Bool.and_self, ↓reduceIte]
                exact lovasz_chain_of_minorB (readB sf bBase k) hdet_sf (a := a) h2.1 h2.2.1.le h2.2.2
                  (fun t ht1 ht2 => by have hr := hredf t (by omega) (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at hr)
                  (fun t ht1 ht2 => hlovf t ht1 (by omega))
              · have hb2 : (decide (a ≤ l) && decide (l < j) && decide (j < c)) = false :=
                  Bool.eq_false_iff.mpr fun h => h2 (by
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩)
                rw [hb2, if_neg (by decide)]
                have hcl_j_old : j < a ∨ c ≤ j →
                    match tr.dirty with | .clean => True | .primal p cp => ¬(p < j ∧ j < cp) | .stale b => j < b := by
                  intro hout
                  cases hd : tr.dirty with
                  | clean => trivial
                  | primal p cp => rw [hd] at hdirty_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hdirty_ok; omega
                  | stale _ => rw [hd] at hdirty_ok; simp at hdirty_ok
                by_cases h3 : a ≤ l ∧ l < c ∧ c ≤ j
                · simp only [h3.1, h3.2.1, h3.2.2, decide_true, Bool.and_self, ↓reduceIte]
                  rw [hgs_out_sf j hjk (Or.inr h3.2.2)]
                  exact hgswinf (((50 : ℚ) / 37) ^ (maxRange a c (fun s' => tr.getM s' j)) * gsSqQ (readB s bBase k) j hjk)
                    (fun u hu hu1 hu2 => (hbi.hM hinit u j (by omega) hjk (hcl_j_old (Or.inr h3.2.2))).trans (mul_le_mul_of_nonneg_right
                      (pow_le_pow_right₀ (by norm_num) (le_maxRange (fun s' => tr.getM s' j) hu1 hu2))
                      (gsSqQ_pos (readB s bBase k) hbi.hdet hjk).le))
                    l (by omega) h3.1 h3.2.1
                · have hb3 : (decide (a ≤ l) && decide (l < c) && decide (c ≤ j)) = false :=
                    Bool.eq_false_iff.mpr fun h => h3 (by
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩)
                  rw [hb3, if_neg (by decide)]
                  rw [hgs_out_sf l (by omega) (by omega), hgs_out_sf j hjk (by omega)]
                  exact hbi.hM hinit l j hlj hjk (hcl_j_old (by omega))
          hse := fun _ p hpk hgt => by
            have hgetSe : ({ tr with
                M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                  if l'.val < a && a ≤ j'.val && j'.val < c then lllMa tr a c l'.val + (j'.val - a)
                  else if a ≤ l'.val && l'.val < j'.val && j'.val < c then j'.val - l'.val
                  else if a ≤ l'.val && l'.val < c && c ≤ j'.val then maxRange a c (fun s' => tr.getM s' j'.val)
                  else tr.getM l'.val j'.val
                svpEnd := List.ofFn fun (t : Fin tr.k) =>
                  if a ≤ t.val && t.val < c then 0
                  else if t.val < a && tr.getSe t.val < c then 0
                  else if c ≤ t.val then 0
                  else tr.getSe t.val
                redEnd := c
                dirty := .clean
                lastLll := some (a, c) } : PhaseTrack).getSe p =
                if a ≤ p && p < c then 0
                else if p < a && tr.getSe p < c then 0
                else if c ≤ p then 0
                else tr.getSe p := by
              unfold PhaseTrack.getSe; simp [htrk, hpk]
            rw [hgetSe] at hgt ⊢
            by_cases hpa : p < a
            · have hb1 : (decide (a ≤ p) && decide (p < c)) = false := by simp [show ¬a ≤ p by omega]
              simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
              by_cases hlt : tr.getSe p < c
              · simp [hpa, hlt] at hgt
              · have hb2 : (decide (p < a) && decide (tr.getSe p < c)) = false := by simp [hlt]
                rw [hb2, if_neg (by decide), if_neg (by omega : ¬c ≤ p)] at hgt ⊢
                obtain ⟨hse_k, hmin⟩ := hbi.hse hinit p hpk hgt
                refine ⟨hse_k, svpMinAt_of_unimod_sub hbi.hdet hdet_sf hpa.le hac (by omega) hse_k hunim_sf ?_ hmin⟩
                rw [hgs_out_sf p hpk (Or.inl hpa)]
            · by_cases hpc' : p < c
              · simp [show a ≤ p by omega, hpc'] at hgt
              · have hb1 : (decide (a ≤ p) && decide (p < c)) = false := by simp [hpc']
                have hb2 : (decide (p < a) && decide (tr.getSe p < c)) = false := by simp [hpa]
                rw [hb1, if_neg (by decide), hb2, if_neg (by decide), if_pos (by omega : c ≤ p)] at hgt
                omega
          hdirty := fun _ _ h => by simp at h
          hdirty_se := fun _ _ h => by simp at h
          hlastLll := fun a0 c0 hll => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hll
            obtain ⟨rfl, rfl⟩ := hll
            refine ⟨hac, hck, hredf, hlovf, fun _ _ => ⟨readB s bBase k, hbi.hdet, hunim_sf, fun l hla B_any hunim_any hdet_any => ?_⟩⟩
            have hgetM : ({ tr with
                M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                  if l'.val < a && a ≤ j'.val && j'.val < c then lllMa tr a c l'.val + (j'.val - a)
                  else if a ≤ l'.val && l'.val < j'.val && j'.val < c then j'.val - l'.val
                  else if a ≤ l'.val && l'.val < c && c ≤ j'.val then maxRange a c (fun s' => tr.getM s' j'.val)
                  else tr.getM l'.val j'.val
                svpEnd := List.ofFn fun (t : Fin tr.k) =>
                  if a ≤ t.val && t.val < c then 0
                  else if t.val < a && tr.getSe t.val < c then 0
                  else if c ≤ t.val then 0
                  else tr.getSe t.val
                redEnd := c
                dirty := .clean
                lastLll := some (a, c) } : PhaseTrack).getM l a = lllMa tr a c l := by
              unfold PhaseTrack.getM; simp [htrk, show l < k by omega, show a < k by omega, hla, hac]
            rw [hgetM, hgs_out_sf l (by omega) (Or.inl hla)]
            exact hMa_bound ha_pos hinit hdirty_ok B_any hdet_any hunim_any l hla }

/-- Phased `.primalSvp a c` step handler for `ops29..ops33`. -/
theorem aeps_primal_step_dim33 {regions : MemoryRegions}
    {bBase mBase nBase eBase euBuf k L sb tb dataBase : ℕ}
    (ctx : AepsExecCtx regions bBase mBase nBase eBase euBuf k L sb tb dataBase)
    (s : State) (a c ptr : ℕ) (rest : List AepsOp)
    (hac : a < c) (hck : c ≤ k) (hd16 : c - a ≤ 16)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_do_primal))
    (hinv : AepsInv ctx s)
    (hphase : AepsPhaseInv (.primalSvp a c :: rest) (readB s bBase k))
    (h264 : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272 : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (h288 : rdW s (sb + 288) = BitVec.ofNat 64 (ptr + 8))
    (h296 : rdW s (sb + 296) = BitVec.ofNat 64 rest.length) :
    ∃ sf : State,
      GuardedRunsLe regions s sf
        (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
          cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L)
        (15 + cBlllBareiss k L + (cPrimalBlockEnum (c - a) L + 16) +
          cPrimalEuclid k (c - a) + cBlllBareiss k L + cSrRow k L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_aeps_lp) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (AepsMod bBase mBase nBase eBase euBuf k L sb tb) ∧
      AepsInv ctx sf ∧
      AepsPhaseInv rest (readB sf bBase k) ∧
      rdW sf (sb + 288) = BitVec.ofNat 64 (ptr + 8) ∧
      rdW sf (sb + 296) = BitVec.ofNat 64 rest.length ∧
      OpSpec k hermiteR (.primalSvp a c) (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ := by
  obtain ⟨tr, htok, hbi⟩ := hphase
  have hk33 := ctx.hk33
  have htrk : tr.k = k := hbi.hk
  dsimp only [trackOpsOk] at htok
  cases hst : stepTrack tr (.primalSvp a c) with
  | none => rw [hst] at htok; simp at htok
  | some tr' =>
    rw [hst] at htok
    have hpre_ok : tr.initialized = true ∧ a ≤ 21 ∧
        ((c ≤ 31 ∧ c - a ≤ 14) ∨ (c ≤ 30 ∧ c - a ≤ 15) ∨ (c ≤ 29 ∧ c - a ≤ 16)) ∧
        (match tr.dirty with | .clean => true | .primal _ _ => false | .stale b => c ≤ b) ∧
        (∃ a0 c0, tr.lastLll = some (a0, c0) ∧ a0 ≤ a ∧ c ≤ c0) := by
      dsimp only [stepTrack] at hst
      by_cases hcond : (tr.initialized && decide (a < c) && decide (c ≤ tr.k) && decide (a ≤ 21) &&
          decide (c - a ≤ 16) &&
          ((decide (c ≤ 31) && decide (c - a ≤ 14)) || (decide (c ≤ 30) && decide (c - a ≤ 15)) ||
            (decide (c ≤ 29) && decide (c - a ≤ 16))) &&
          (match tr.dirty with | .clean => true | .primal _ _ => false | .stale b => decide (c ≤ b)) &&
          (match tr.lastLll with | none => false | some (a0, c0) => decide (a0 ≤ a) && decide (c ≤ c0))) = true
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨hi, _⟩, _⟩, ha21⟩, _⟩, hwin⟩, hdir⟩, hlll⟩ := hcond
        refine ⟨hi, ha21, ?_, ?_, ?_⟩
        · rcases hwin with (h1 | h2) | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · cases hd : tr.dirty with
          | clean => rfl
          | primal _ _ => rw [hd] at hdir; simp at hdir
          | stale b => rw [hd] at hdir; simpa using hdir
        · cases hl : tr.lastLll with
          | none => simp [hl] at hlll
          | some ac => rw [hl] at hlll; simp only [Bool.and_eq_true, decide_eq_true_eq] at hlll; exact ⟨ac.1, ac.2, rfl, hlll⟩
      · have hbf := Bool.eq_false_iff.mpr hcond
        cases hd : tr.dirty <;> cases hl : tr.lastLll with
        | none =>
          simp only [hd, hl, Bool.and_false, Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
        | some ac =>
          rcases ac with ⟨a0, c0⟩
          simp only [hd, hl] at hbf hst
          rw [hbf] at hst; simp only [Bool.not_false, ↓reduceIte, reduceCtorEq] at hst
    obtain ⟨hinit, ha21, hwin_ok, hdirty_ok, a0, c0, hll_eq, ha0a, hcc0⟩ := hpre_ok
    obtain ⟨ha0c0, hc0k, hred_c0, hlov_c0, hpre_lll⟩ := hbi.hlastLll a0 c0 hll_eq
    have htr'_eq : tr' = { tr with
        M := List.ofFn fun (l : Fin tr.k) => List.ofFn fun (j : Fin tr.k) =>
          if l.val < a && j.val == a then
            if (match tr.lastLll with | some (a0', c0') => a0' == a && c ≤ c0' | none => false) then tr.getM l.val a
            else if c ≤ (if a > 0 then tr.getSe (a - 1) else 0) then (if l.val == a - 1 then 0 else tr.getM l.val (a - 1)) + 1
            else maxRange a c (fun t => tr.getM l.val t)
          else if a < l.val && l.val < c && c ≤ j.val then maxRange a c (fun s' => tr.getM s' j.val)
          else if l.val < a && a < j.val && j.val < c then maxRange a c (fun t => tr.getM l.val t)
          else tr.getM l.val j.val
        svpEnd := List.ofFn fun (t : Fin tr.k) =>
          if t.val == a then c
          else if a < t.val && t.val < c then 0
          else if t.val < a && tr.getSe t.val < c then 0
          else if c ≤ t.val then 0
          else tr.getSe t.val
        redEnd := a + 1
        dirty := match tr.dirty with | .clean => .primal a c | _ => .stale a
        lastLll := none } := by
      dsimp only [stepTrack] at hst
      have hcond_t : (tr.initialized && decide (a < c) && decide (c ≤ tr.k) && decide (a ≤ 21) &&
          decide (c - a ≤ 16) &&
          ((decide (c ≤ 31) && decide (c - a ≤ 14)) || (decide (c ≤ 30) && decide (c - a ≤ 15)) ||
            (decide (c ≤ 29) && decide (c - a ≤ 16))) &&
          (match tr.dirty with | .clean => true | .primal _ _ => false | .stale b => decide (c ≤ b)) &&
          (match tr.lastLll with | none => false | some (a0', c0') => decide (a0' ≤ a) && decide (c ≤ c0'))) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨⟨⟨⟨hinit, hac⟩, by omega⟩, ha21⟩, hd16⟩, ?_⟩, ?_⟩, ?_⟩
        · rcases hwin_ok with h1 | h2 | h3
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3
        · cases hd : tr.dirty with
          | clean => rfl
          | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
          | stale b => rw [hd] at hdirty_ok; simpa using hdirty_ok
        · rw [hll_eq]; simp [ha0a, hcc0]
      cases hd : tr.dirty <;> (
        simp only [hd, hll_eq] at hcond_t hst
        rw [hcond_t] at hst
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
        simpa only [hd, hll_eq] using hst.symm)
    have hμ_c : ∀ r s', r < c → s' < r → |muN (readB s bBase k) r s'| ≤ (1 : ℚ) / 2 := by
      intro r s' hrc hsr
      have hrk : r < k := by omega
      have hsk : s' < k := by omega
      have hred_rs := hred_c0 r (by omega) s' hsr
      have hbd_pos : (0 : ℚ) < (bD (gramMat (readB s bBase k)) (s' + 1) : ℚ) := by
        exact_mod_cast bD_gram_pos (readB s bBase k) hbi.hdet (by omega)
      have hm_eq := minorB_eq_bD_mul_gsMuQ (readB s bBase k) hbi.hdet hsk hrk hsr.le
      have hredQ : (2 : ℚ) * |(minorB (gramMat (readB s bBase k)) s' r s' : ℚ)| ≤
          (bD (gramMat (readB s bBase k)) (s' + 1) : ℚ) := by exact_mod_cast hred_rs
      rw [hm_eq, abs_mul, abs_of_pos hbd_pos] at hredQ
      simp only [muN, hrk, hsk, dif_pos, and_self, ↓reduceDIte]
      nlinarith
    have hlov_ac : ∀ t (hat : a ≤ t) (htc : t < c), ∀ r (har : a ≤ r) (hrt : r < t),
        gsSqQ (readB s bBase k) r (by omega) ≤ ((50 : ℚ) / 37) ^ (t - r) * gsSqQ (readB s bBase k) t (by omega) :=
      fun t hat htc r har hrt => lovasz_chain_of_minorB (readB s bBase k) hbi.hdet (a := a) har hrt.le htc
        (fun u hu1 hu2 => by have hr := hred_c0 u (by omega) (u - 1) (by omega); rwa [show u - 1 + 1 = u by omega] at hr)
        (fun u hu1 hu2 => hlov_c0 u (by omega) (by omega))
    have hB_bnd : ∀ r col : Fin k, a ≤ r.val → r.val < c → (readB s bBase k r col).natAbs ≤ 18 * 2 ^ 25 := by
      intro r col hr1 hr2
      have hrow_r : rowSqQ (readB s bBase k) r.val r.isLt ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
        refine hbi.hrow_clean r.val r.isLt ?_
        cases hd : tr.dirty with
        | clean => trivial
        | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
        | stale b => rw [hd] at hdirty_ok; simp only [decide_eq_true_eq] at hdirty_ok; omega
      have hsq : ((readB s bBase k r col : ℤ) : ℚ) ^ 2 ≤ 9 * ((33 : ℚ) * (2 : ℚ) ^ 50) := by
        rw [rowSqQ_eq_sum] at hrow_r
        exact (Finset.single_le_sum (f := fun c' : Fin k => ((readB s bBase k r c' : ℤ) : ℚ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ col)).trans hrow_r
      have hnat_sq : ((readB s bBase k r col).natAbs : ℚ) ^ 2 ≤ ((18 * 2 ^ 25 : ℕ) : ℚ) ^ 2 := by
        rw [natAbs_sq_eq_sq_q]; exact hsq.trans (by norm_num)
      by_contra hgt; push Not at hgt
      have hgtQ : ((18 * 2 ^ 25 : ℕ) : ℚ) < ((readB s bBase k r col).natAbs : ℚ) := by exact_mod_cast hgt
      nlinarith
    obtain ⟨sf, rsf, hpcf, hcs, hmem, hinvf, h288f, h296f, _, hopspec, hred_a, hrows_out,
        B_eu, x, hBeu_ne, hbD_eq, hchain, hcolBnd, hpr_le, hopt, g_eu, hg_ne, hrow_eu⟩ :=
      aeps_op_primal_step (M_B := 18 * 2 ^ 25) ctx hac hck hd16 (by decide) hpc hinv h264 h272
        (fun t ht1 ht2 => by have hr := hred_c0 t (by omega) (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at hr)
        (fun r l hl hlr hrc => hred_c0 r (by omega) l hlr)
        (fun t ht1 ht2 => hlov_c0 t (by omega) (by omega))
        hB_bnd
        (fun B' hB'_bnd hB'_out hdet' ⟨x', hch', hpr'⟩ => by
          have hgs' : ∀ t (ht : t < k), gsSqQ B' t ht ≤ (33 : ℚ) * (2 : ℚ) ^ 50 :=
            primal_euclid_gsSqQ_le (readB s bBase k) B' x' hbi.hdet hac hck hbi.hgs
              (hpr'.trans (hbi.hgs a (by omega))) hch'
          refine ⟨fun t ht => (hgs' t ht).trans (by norm_num),
            BlllBdBounds.of_gsSqQ_le_2p56 hdet' (fun t ht => (hgs' t ht).trans (by norm_num)),
            fun r hr => ?_⟩
          by_cases hrac : a ≤ r ∧ r < c
          · have h1 := rowSqQ_le_of_entry_bound B' hr (M := 9821 * (18 * 2 ^ 25)) (fun col => hB'_bnd ⟨r, hr⟩ col hrac.1 hrac.2)
            have hk33q : (k : ℚ) ≤ 33 := by exact_mod_cast hk33
            calc rowSqQ B' r hr ≤ (k : ℚ) * ((9821 * (18 * 2 ^ 25) : ℕ) : ℚ) ^ 2 := h1
              _ ≤ 33 * ((9821 * (18 * 2 ^ 25) : ℕ) : ℚ) ^ 2 := mul_le_mul_of_nonneg_right hk33q (by positivity)
              _ ≤ (2 : ℚ) ^ 108 := by norm_num
          · have hrow_eq : rowSqQ B' r hr = rowSqQ (readB s bBase k) r hr := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              exact Finset.sum_congr rfl fun col _ => by rw [hB'_out ⟨r, hr⟩ (by dsimp only; omega) col]
            rw [hrow_eq]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 r hr)
        (fun B' hpreB' ⟨g', x', hg'_ne, hrow_a', hpr'⟩ => by
          refine ⟨fun r hr l hl => ?_, Or.inr ?_⟩
          · have hG : ∀ u v (hu : u < a) (hv : v < a),
                gramMat B' ⟨u, by omega⟩ ⟨v, by omega⟩ = gramMat (readB s bBase k) ⟨u, by omega⟩ ⟨v, by omega⟩ := by
              intro u v hu hv; unfold gramMat; dsimp only [Matrix.of_apply]
              exact Finset.sum_congr rfl fun col _ => by rw [hpreB' u hu col, hpreB' v hv col]
            have hm_eq : minorB (gramMat B') l r l = minorB (gramMat (readB s bBase k)) l r l := by
              unfold minorB; rw [dif_pos ⟨by omega, by omega, by omega⟩, dif_pos ⟨by omega, by omega, by omega⟩]
              congr 1; ext i j; unfold borderSub; dsimp only [Matrix.of_apply]
              split_ifs <;> exact hG _ _ (by omega) (by omega)
            have hd_eq : bD (gramMat B') (l + 1) = bD (gramMat (readB s bBase k)) (l + 1) := by
              unfold bD; rw [dif_pos (by omega), dif_pos (by omega)]
              congr 1; ext i j; dsimp only [Matrix.of_apply]
              exact hG i.val j.val (by omega) (by omega)
            rw [hm_eq, hd_eq]; exact hred_c0 r (by omega) l hl
          · exact primal_row_a_srRowDirectCert (readB s bBase k) B' hbi.hdet
              hac hck ha21 hd16 hpreB' hμ_c
              (fun t hat htc => by
                by_cases hta : t = a
                · subst hta; simp
                · exact hlov_ac t hat htc a le_rfl (by omega))
              g' x' hg'_ne hrow_a' hpr')
    subst htr'_eq
    have hdet_sf : (Matrix.of (readB sf bBase k)).det ≠ 0 := hinvf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdet_eu : (Matrix.of B_eu).det ≠ 0 := by
      have hd_pos : 0 < bD (gramMat (readB sf bBase k)) k := bD_gram_pos (readB sf bBase k) hdet_sf le_rfl
      rw [hbD_eq k le_rfl] at hd_pos
      intro h0
      have hG_eq : gramMat B_eu = Matrix.of B_eu * (Matrix.of B_eu)ᵀ := by
        ext i j; simp [gramMat, Matrix.mul_apply, Matrix.transpose_apply]
      have h0' : bD (gramMat B_eu) k = 0 := by
        rw [bD_self, hG_eq, Matrix.det_mul, Matrix.det_transpose, h0]; simp
      omega
    have hgs_eu_eq : ∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht = gsSqQ B_eu t ht := fun t ht => by
      rw [gsSqQ_eq_bD_div _ hdet_sf ht, hbD_eq (t + 1) (by omega), hbD_eq t (by omega),
          ← gsSqQ_eq_bD_div _ hdet_eu ht]
    have hgs_sf : ∀ t (ht : t < k), gsSqQ (readB sf bBase k) t ht ≤ (33 : ℚ) * (2 : ℚ) ^ 50 := fun t ht => by
      rw [hgs_eu_eq t ht]
      exact primal_euclid_gsSqQ_le (readB s bBase k) B_eu x hbi.hdet hac hck hbi.hgs
        (hpr_le.trans (hbi.hgs a (by omega))) hchain t ht
    have hunim_sf : UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of (readB sf bBase k))ᵀ a c := hopspec.2.2.2.1
    have hgs_out_sf : ∀ t (ht : t < k), (t < a ∨ c ≤ t) → gsSqQ (readB sf bBase k) t ht = gsSqQ (readB s bBase k) t ht :=
      fun t ht hout => gsSqQ_eq_of_unimod_out hbi.hdet hdet_sf ht hout hunim_sf
    have hpre_eu : ∀ r (hr : r < a), B_eu ⟨r, by omega⟩ = readB s bBase k ⟨r, by omega⟩ := fun r hr => by
      funext col; rw [← hBeu_ne ⟨r, by omega⟩ (by dsimp only; omega) col, hrows_out ⟨r, by omega⟩ (Or.inl hr) col]
    have hsvp_sf : SvpMinAt (readB sf bBase k) a c :=
      svpMinAt_after_primal hbi.hdet hdet_eu hdet_sf hac hck hg_ne hpre_eu hrow_eu
        (hgs_eu_eq a (by omega)) hunim_sf hopt
    have hunim_eu : UnimodularOnWindow (Matrix.of (readB s bBase k))ᵀ (Matrix.of B_eu)ᵀ a c := by
      have hchain_unim : ∀ {j : ℕ} {B0 B1 : Fin k → Fin k → ℤ} {x0 : ℕ → ℤ},
          IsPrimalEuclidChain k a j B0 B1 x0 → j < c →
          UnimodularOnWindow (Matrix.of B0)ᵀ (Matrix.of B1)ᵀ a c := by
        intro j B0 B1 x0 hch
        induction hch with
        | base _ _ => intro _; exact UnimodularOnWindow.refl _ a c
        | @step j' haj' hj'k B0' B1' _ _ U1 hU1 _ _ _ _ _ _ _ ih =>
          intro hj'c
          have h1 : UnimodularOnWindow (Matrix.of B0')ᵀ (Matrix.of (rowTr B0' U1))ᵀ a c :=
            ⟨U1, hU1.mono (by omega) (by omega), by
              ext r col; simp only [rowTr, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
          exact h1.trans (ih (by omega))
      exact hchain_unim hchain (by omega)
    refine ⟨sf, rsf, hpcf, hcs, hmem, hinvf, ⟨_, htok, ?_⟩, h288f.trans h288, h296f.trans h296, hopspec⟩
    refine
      { hk := htrk
        hdet := hdet_sf
        hgs := hgs_sf
        hrow_clean := fun r hr hcl => by
          by_cases hra : r = a
          · subst r
            have hsr := rowSqQ_le_of_size_red (readB sf bBase k) hdet_sf (by norm_num) hgs_sf hr (hred_a a le_rfl)
            have ha32 : (a : ℚ) ≤ 32 := by exact_mod_cast (by omega : a ≤ 32)
            have hfac : (1 + (a : ℚ) / 4) ≤ 9 := by linarith
            exact hsr.trans (mul_le_mul_of_nonneg_right hfac (by norm_num))
          · have hout : r < a ∨ c ≤ r := by
              cases hd : tr.dirty with
              | clean => rw [hd] at hcl; dsimp only at hcl; omega
              | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
              | stale b => rw [hd] at hcl; dsimp only at hcl; omega
            have hrow_eq : rowSqQ (readB sf bBase k) r hr = rowSqQ (readB s bBase k) r hr := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              exact Finset.sum_congr rfl fun col _ => by rw [hrows_out ⟨r, hr⟩ hout col]
            rw [hrow_eq]; refine hbi.hrow_clean r hr ?_
            cases hd : tr.dirty with
            | clean => trivial
            | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
            | stale b =>
              rw [hd] at hcl hdirty_ok; dsimp only at hcl; simp only [decide_eq_true_eq] at hdirty_ok; omega
        hred := fun r hr _ l hl => hred_a r (by dsimp only at hr; omega) l hl
        hM := fun _ l j hlj hjk hcl_j => by
          have hgetM : ({ tr with
              M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                if l'.val < a && j'.val == a then
                  if (match tr.lastLll with | some (a0', c0') => a0' == a && c ≤ c0' | none => false) then tr.getM l'.val a
                  else if c ≤ (if a > 0 then tr.getSe (a - 1) else 0) then (if l'.val == a - 1 then 0 else tr.getM l'.val (a - 1)) + 1
                  else maxRange a c (fun t => tr.getM l'.val t)
                else if a < l'.val && l'.val < c && c ≤ j'.val then maxRange a c (fun s' => tr.getM s' j'.val)
                else if l'.val < a && a < j'.val && j'.val < c then maxRange a c (fun t => tr.getM l'.val t)
                else tr.getM l'.val j'.val
              svpEnd := List.ofFn fun (t : Fin tr.k) =>
                if t.val == a then c
                else if a < t.val && t.val < c then 0
                else if t.val < a && tr.getSe t.val < c then 0
                else if c ≤ t.val then 0
                else tr.getSe t.val
              redEnd := a + 1
              dirty := match tr.dirty with | .clean => .primal a c | _ => .stale a
              lastLll := none } : PhaseTrack).getM l j =
              if l < a && j == a then
                if (match tr.lastLll with | some (a0', c0') => a0' == a && c ≤ c0' | none => false) then tr.getM l a
                else if c ≤ (if a > 0 then tr.getSe (a - 1) else 0) then (if l == a - 1 then 0 else tr.getM l (a - 1)) + 1
                else maxRange a c (fun t => tr.getM l t)
              else if a < l && l < c && c ≤ j then maxRange a c (fun s' => tr.getM s' j)
              else if l < a && a < j && j < c then maxRange a c (fun t => tr.getM l t)
              else tr.getM l j := by
            unfold PhaseTrack.getM; simp [htrk, show l < k by omega, hjk]
          rw [hgetM]
          have hcl_j_old : match tr.dirty with | .clean => True | .primal p cp => ¬(p < j ∧ j < cp) | .stale b => j < b := by
            cases hd : tr.dirty with
            | clean => trivial
            | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
            | stale b => rw [hd] at hcl_j hdirty_ok; dsimp only at hcl_j; simp only [decide_eq_true_eq] at hdirty_ok; omega
          have hj_not_mid : ¬(a < j ∧ j < c) := by
            cases hd : tr.dirty with
            | clean => rw [hd] at hcl_j; dsimp only at hcl_j; exact hcl_j
            | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
            | stale b => rw [hd] at hcl_j; dsimp only at hcl_j; omega
          by_cases h1 : l < a ∧ j = a
          · obtain ⟨hla, hj_eq⟩ := h1
            subst j
            simp only [hla, decide_true, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            rw [hgs_out_sf l (by omega) (Or.inl hla)]
            by_cases hsame : a0 = a
            · subst hsame
              rw [hll_eq]; simp only [beq_self_eq_true, hcc0, decide_true, Bool.and_self, ↓reduceIte]
              obtain ⟨B_pre, hdet_pre, hunim_pre, hbound_pre⟩ := hpre_lll (by omega) (by omega)
              exact hbound_pre l hla (readB sf bBase k) (hunim_pre.trans (hunim_sf.mono le_rfl hcc0)) hdet_sf
            · rw [hll_eq]; simp only [beq_false_of_ne hsame, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have ha_pos : 0 < a := by omega
              rw [if_pos ha_pos]
              by_cases hcse : c ≤ tr.getSe (a - 1)
              · rw [if_pos hcse]
                have hse_le : tr.getSe (a - 1) ≤ k := (hbi.hse hinit (a - 1) (by omega) (by omega)).1
                have hmin_se : a < tr.getSe (a - 1) → SvpMinAt (readB s bBase k) (a - 1) (tr.getSe (a - 1)) :=
                  fun _ => (hbi.hse hinit (a - 1) (by omega) (by omega)).2
                rcases gsSqQ_ge_of_unimod_svp hbi.hdet hdet_sf (by omega) hac hck hse_le hunim_sf hmin_se with
                  ⟨_, hgs_m1⟩ | ⟨t, ht1, ht2, _⟩
                · have hgs_l_m1 : gsSqQ (readB s bBase k) l (by omega) ≤
                      ((50 : ℚ) / 37) ^ (if l == a - 1 then 0 else tr.getM l (a - 1)) * gsSqQ (readB s bBase k) (a - 1) (by omega) := by
                    by_cases heq : l = a - 1
                    · subst heq; simp
                    · rw [beq_false_of_ne heq]; simp only [Bool.false_eq_true, ↓reduceIte]
                      refine hbi.hM hinit l (a - 1) (by omega) (by omega) ?_
                      cases hd : tr.dirty with
                      | clean => trivial
                      | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
                      | stale b => rw [hd] at hdirty_ok; simp only [decide_eq_true_eq] at hdirty_ok; omega
                  calc gsSqQ (readB s bBase k) l (by omega)
                      ≤ ((50 : ℚ) / 37) ^ (if l == a - 1 then 0 else tr.getM l (a - 1)) * gsSqQ (readB s bBase k) (a - 1) (by omega) := hgs_l_m1
                    _ ≤ ((50 : ℚ) / 37) ^ (if l == a - 1 then 0 else tr.getM l (a - 1)) * (((50 : ℚ) / 37) * gsSqQ (readB sf bBase k) a hjk) :=
                          mul_le_mul_of_nonneg_left hgs_m1 (by positivity)
                    _ = ((50 : ℚ) / 37) ^ ((if l == a - 1 then 0 else tr.getM l (a - 1)) + 1) * gsSqQ (readB sf bBase k) a hjk := by
                          rw [pow_succ]; ring
                · have := le_max_right a (tr.getSe (a - 1)); omega
              · rw [if_neg hcse]
                obtain ⟨t_max, _, htm_a, htm_c, _, _, _, _, hgs_tm⟩ :=
                  gsSqQ_ge_of_unimod_window hbi.hdet hdet_sf hac hck hunim_sf
                have hMlt : gsSqQ (readB s bBase k) l (by omega) ≤ ((50 : ℚ) / 37) ^ (tr.getM l t_max) * gsSqQ (readB s bBase k) t_max (by omega) := by
                  refine hbi.hM hinit l t_max (by omega) (by omega) ?_
                  cases hd : tr.dirty with
                  | clean => trivial
                  | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
                  | stale b => rw [hd] at hdirty_ok; simp only [decide_eq_true_eq] at hdirty_ok; omega
                have hpow : ((50 : ℚ) / 37) ^ (tr.getM l t_max) ≤ ((50 : ℚ) / 37) ^ (maxRange a c fun t => tr.getM l t) :=
                  pow_le_pow_right₀ (by norm_num) (le_maxRange (fun t => tr.getM l t) htm_a htm_c)
                calc gsSqQ (readB s bBase k) l (by omega)
                    ≤ ((50 : ℚ) / 37) ^ (tr.getM l t_max) * gsSqQ (readB s bBase k) t_max (by omega) := hMlt
                  _ ≤ ((50 : ℚ) / 37) ^ (tr.getM l t_max) * gsSqQ (readB sf bBase k) a hjk :=
                        mul_le_mul_of_nonneg_left hgs_tm (by positivity)
                  _ ≤ ((50 : ℚ) / 37) ^ (maxRange a c fun t => tr.getM l t) * gsSqQ (readB sf bBase k) a hjk :=
                        mul_le_mul_of_nonneg_right hpow (gsSqQ_pos (readB sf bBase k) hdet_sf hjk).le
          · have hb1 : (decide (l < a) && (j == a)) = false :=
              Bool.eq_false_iff.mpr fun h => h1 (by
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h)
            rw [hb1]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : a < l ∧ l < c ∧ c ≤ j
            · simp only [h2.1, h2.2.1, h2.2.2, decide_true, Bool.and_self, ↓reduceIte]
              rw [hgs_out_sf j hjk (Or.inr h2.2.2), hgs_eu_eq l (by omega)]
              have hM_win : ∀ t (ht : t < k), a ≤ t → t < c →
                  gsSqQ (readB s bBase k) t ht ≤ ((50 : ℚ) / 37) ^ (maxRange a c fun s' => tr.getM s' j) * gsSqQ (readB s bBase k) j hjk :=
                fun t ht ht1 ht2 => (hbi.hM hinit t j (by omega) hjk hcl_j_old).trans (mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num) (le_maxRange (fun s' => tr.getM s' j) ht1 ht2))
                  (gsSqQ_pos (readB s bBase k) hbi.hdet hjk).le)
              exact primal_euclid_gsSqQ_window_le (readB s bBase k) B_eu x hbi.hdet hac hck hM_win
                (hpr_le.trans (hM_win a (by omega) le_rfl hac)) hchain l (by omega) h2.1.le h2.2.1
            · have hb2 : (decide (a < l) && decide (l < c) && decide (c ≤ j)) = false :=
                Bool.eq_false_iff.mpr fun h => h2 (by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩)
              have hb3 : (decide (l < a) && decide (a < j) && decide (j < c)) = false :=
                Bool.eq_false_iff.mpr fun h => hj_not_mid (by
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.2, h.2⟩)
              rw [hb2, hb3]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hla : l = a
              · subst l
                have hjc : c ≤ j := by omega
                rw [hgs_out_sf j hjk (Or.inr hjc), hgs_eu_eq a (by omega)]
                have hgs_a_le : gsSqQ B_eu a (by omega) ≤ gsSqQ (readB s bBase k) a (by omega) := by
                  have h1 : gsSqQ B_eu a (by omega) ≤ primalSqNormQ (readB s bBase k) a c x := by
                    have hpre_eu' : ∀ r (hr : r < a), B_eu ⟨r, by omega⟩ = readB s bBase k ⟨r, by omega⟩ := hpre_eu
                    have := svpMinAt_after_primal hbi.hdet hdet_eu hdet_sf hac hck hg_ne hpre_eu' hrow_eu
                      (hgs_eu_eq a (by omega)) hunim_sf hopt
                    have h2 := primal_combo_gsSqQ_le (readB s bBase k) B_eu x g_eu hbi.hdet hdet_eu le_rfl hac hck
                      (fun r _ hr => hpre_eu' r hr) hrow_eu hg_ne
                    exact h2
                  exact h1.trans hpr_le
                exact hgs_a_le.trans (hbi.hM hinit a j hlj hjk hcl_j_old)
              · rw [hgs_out_sf l (by omega) (by omega), hgs_out_sf j hjk (by omega)]
                exact hbi.hM hinit l j hlj hjk hcl_j_old
        hse := fun _ p hpk hgt => by
          have hgetSe : ({ tr with
              M := List.ofFn fun (l' : Fin tr.k) => List.ofFn fun (j' : Fin tr.k) =>
                if l'.val < a && j'.val == a then
                  if (match tr.lastLll with | some (a0', c0') => a0' == a && c ≤ c0' | none => false) then tr.getM l'.val a
                  else if c ≤ (if a > 0 then tr.getSe (a - 1) else 0) then (if l'.val == a - 1 then 0 else tr.getM l'.val (a - 1)) + 1
                  else maxRange a c (fun t => tr.getM l'.val t)
                else if a < l'.val && l'.val < c && c ≤ j'.val then maxRange a c (fun s' => tr.getM s' j'.val)
                else if l'.val < a && a < j'.val && j'.val < c then maxRange a c (fun t => tr.getM l'.val t)
                else tr.getM l'.val j'.val
              svpEnd := List.ofFn fun (t : Fin tr.k) =>
                if t.val == a then c
                else if a < t.val && t.val < c then 0
                else if t.val < a && tr.getSe t.val < c then 0
                else if c ≤ t.val then 0
                else tr.getSe t.val
              redEnd := a + 1
              dirty := match tr.dirty with | .clean => .primal a c | _ => .stale a
              lastLll := none } : PhaseTrack).getSe p =
              if p == a then c
              else if a < p && p < c then 0
              else if p < a && tr.getSe p < c then 0
              else if c ≤ p then 0
              else tr.getSe p := by
            unfold PhaseTrack.getSe; simp [htrk, hpk]
          rw [hgetSe] at hgt ⊢
          by_cases hpa : p = a
          · subst hpa; simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨hck, hsvp_sf⟩
          · rw [if_neg (by simp [hpa])] at hgt ⊢
            by_cases hlt : p < a
            · have hb1 : (decide (a < p) && decide (p < c)) = false := by simp [show ¬a < p by omega]
              simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
              by_cases hse_lt : tr.getSe p < c
              · simp [hlt, hse_lt] at hgt
              · have hb2 : (decide (p < a) && decide (tr.getSe p < c)) = false := by simp [hse_lt]
                rw [hb2, if_neg (by decide), if_neg (by omega : ¬c ≤ p)] at hgt ⊢
                obtain ⟨hse_k, hmin⟩ := hbi.hse hinit p hpk hgt
                refine ⟨hse_k, svpMinAt_of_unimod_sub hbi.hdet hdet_sf hlt.le hac (by omega) hse_k hunim_sf ?_ hmin⟩
                rw [hgs_out_sf p hpk (Or.inl hlt)]
            · by_cases hpc' : p < c
              · simp [show a < p by omega, hpc'] at hgt
              · have hb1 : (decide (a < p) && decide (p < c)) = false := by simp [hpc']
                have hb2 : (decide (p < a) && decide (tr.getSe p < c)) = false := by simp [hlt]
                rw [hb1, if_neg (by decide), hb2, if_neg (by decide), if_pos (by omega : c ≤ p)] at hgt
                omega
        hdirty := fun p cp hdir => by
          cases hd : tr.dirty with
          | clean =>
            rw [hd] at hdir; simp only [DirtyState.primal.injEq] at hdir
            obtain ⟨rfl, rfl⟩ := hdir
            refine ⟨hac, hck, hwin_ok, hsvp_sf, readB s bBase k, x, hbi.hdet,
              fun r hr => funext (hrows_out ⟨r, by omega⟩ (Or.inl hr)),
              hμ_c, hlov_ac, hpr_le,
              fun r hr => hbi.hrow_clean r (by omega) (by simp [hd]),
              fun t_max hpt htc hxtm hxgt => by
                rw [hgs_eu_eq a (by omega)]
                exact gsSqQ_eu_ge_tmax hbi.hdet hdet_eu hpt htc hck hg_ne hxtm hxgt hunim_eu hrow_eu,
              fun i hpi hic => ?_⟩
            have hsf_eu_i : readB sf bBase k ⟨i, by omega⟩ = B_eu ⟨i, by omega⟩ :=
              funext (hBeu_ne ⟨i, by omega⟩ (by dsimp only; omega))
            have hdec := primal_colBnd_row_decomp hac hck (readB s bBase k) B_eu x hcolBnd i hpi hic
            have hnz_tail := primal_colBnd_exists_nz_tail hck (readB s bBase k) x (j := c - 1) (by omega) hcolBnd
              (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun hne => ⟨c - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hne⟩) (fun _ => rfl) i hpi (by omega)
            rw [hsf_eu_i]
            rcases hdec with h1 | h2 | ⟨v, u, gc, gp, vi, hgc, hgp, hv, hu, hrv, hvi⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · rcases hnz_tail with h1 | h2 | hex
              · exact Or.inl (funext h1)
              · exact Or.inr (Or.inl (funext h2))
              · exact Or.inr (Or.inr ⟨v, u, gc, gp, vi, hex, hgc, hgp, hv, hu, hrv, hvi⟩)
          | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
          | stale _ => rw [hd] at hdir; simp at hdir
        hdirty_se := fun p cp hdir => by
          cases hd : tr.dirty with
          | clean =>
            rw [hd] at hdir; simp only [DirtyState.primal.injEq] at hdir
            obtain ⟨rfl, rfl⟩ := hdir
            unfold PhaseTrack.getSe; simp [htrk, show a < k by omega]
          | primal _ _ => rw [hd] at hdirty_ok; simp at hdirty_ok
          | stale _ => rw [hd] at hdir; simp at hdir
        hlastLll := fun _ _ h => by simp at h }

/-- Complete `AepsPhasedStepContract` for `dim-32` (`k = 29..32`). -/
theorem aeps_phased_step_contract_dim33 {p k : ℕ}
    (hk2 : 2 ≤ k) (hkp : k ≤ p) (hp32 : p ≤ 32) :
    AepsPhasedStepContract (RiscvChallenge.mk_aepsExecCtx hk2 hkp hp32)
      (fun ops s => AepsPhaseInv ops (readB s (DIMENSION_INPUT_BASE + 8) k)) :=
  aeps_phased_step_contract_of_handlers (RiscvChallenge.mk_aepsExecCtx hk2 hkp hp32)
    AepsPhaseInv
    (fun _ hptr => hptr.1)
    (aeps_lll_step_dim33 (RiscvChallenge.mk_aepsExecCtx hk2 hkp hp32))
    (aeps_primal_step_dim33 (RiscvChallenge.mk_aepsExecCtx hk2 hkp hp32))
    (fun s a c ptr rest _ _ _ _ _ hphase => by
      obtain ⟨tr, htok, _⟩ := hphase
      simp [trackOpsOk, stepTrack] at htok)

/-- **Unconditional `dim-32` `RiscvPrefixCertificate` (`γ = 4571/1000`, `W = 9.9e19`, `S = 1,852,192`):**
instantiates `RiscvChallenge.certificate_of_aeps_phased` with `AepsPhaseInv`,
`aeps_phase_init`, `aeps_phased_step_contract_dim33`, and `cPrimalBlockEnum_le_22e17`
(zero `sorry`, zero axioms)! -/
theorem certificate_dim33 :
    RiscvPrefixCertificate RiscvChallenge.n image RiscvChallenge.cycleBound RiscvChallenge.spaceBound
      RiscvChallenge.gammaNumerator RiscvChallenge.gammaDenominator :=
  RiscvChallenge.certificate_of_aeps_phased
    (fun _ k _ _ _ ops s => AepsPhaseInv ops (readB s (DIMENSION_INPUT_BASE + 8) k))
    (fun _ k _ hkp hp32 s0 hk29 hinv hrows =>
      aeps_phase_init hk29 (by omega) (readB s0 (DIMENSION_INPUT_BASE + 8) k)
        hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hrows)
    (fun _ _ hk2 hkp hp32 => aeps_phased_step_contract_dim33 hk2 hkp hp32)
    (fun _ hd => cPrimalBlockEnum_le_22e17 hd)

end Dim33PhasedClosure

end HermiteSVP.AepsDim33Wire
