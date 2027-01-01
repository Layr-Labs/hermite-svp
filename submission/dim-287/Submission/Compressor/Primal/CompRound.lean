import Submission.Compressor.Primal.CompRoundSteps

/-!
# Shared Relocatable Division-Free High/Low-Split `comp_round_tri` Kernel

Exports the self-contained 365-instruction RV64IM kernel `compRoundTriCode` and its
master relocatable correctness & matrix-factorization specifications:
- `compRoundTri_spec`: exact bit-level agreement with `compRoundZRef` + `GuardedRunsLe`
  explicit cycle bound `compRoundTotalCyc c` + `IsCalleeSaved` + `MemExcept (m.ModRange c)`.
- `compRoundTri_matrix_spec`: direct algebraic factorization
  `castIntMatrix Z = (1 + F_round) * (Matrix.diagonal d_real * U_hi) + E_acc`,
  reusable identically by Project 1 (Primal) and Project 2 (Dual Mode A & Mode B).
-/

namespace Compressor.Primal

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common
open Matrix

private theorem cr_ne_loop' {r : Reg} (hr : CRReg r) : r ≠ .x24 ∧ r ≠ .x25 ∧ r ≠ .x26 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- One strict upper-triangle column step `j = i + 1 + d` (`89..173 -> 89`). -/
private theorem compRound_offdiag_step {regions image base c m s0 u i d}
    (ctx : CRCtx regions image base c m s0) (hinv_d : CRInv c m s0 u)
    (hi : i < c.k) (hd : d < c.k - (i + 1))
    (hpc_d : u.pc = pcAt (base + 89))
    (hsi_d : u.getReg .x24 = BitVec.ofNat 64 i)
    (hsj_d : u.getReg .x25 = BitVec.ofNat 64 (i + 1 + d))
    (hfit : CompRoundFit c
      (fun r => getS s0 (m.dEntry c r) c.L_u0)
      (fun r col => getS s0 (m.uHiEntry c r col) c.L_mu_hi)
      (fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo))
    (hZ_d : ∀ col < i + 1 + d, getS u (m.zEntry c i col) c.L_Z =
      (compRoundRowAux c.L_res c.w_hi c.w_lo
        (getS s0 (m.dEntry c i) c.L_u0)
        (fun col => getS s0 (m.uHiEntry c i col) c.L_mu_hi)
        (fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo) i (i + 1 + d)).1 col)
    (hE_d : ∀ l, i ≤ l → l < i + 1 + d → getS u (m.eNegEntry c l) c.L_mul_lo =
      (compRoundRowAux c.L_res c.w_hi c.w_lo
        (getS s0 (m.dEntry c i) c.L_u0)
        (fun col => getS s0 (m.uHiEntry c i col) c.L_mu_hi)
        (fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo) i (i + 1 + d)).2 l) :
    let d_fn := fun r => getS s0 (m.dEntry c r) c.L_u0
    let uhi_fn := fun r col => getS s0 (m.uHiEntry c r col) c.L_mu_hi
    let ulo_fn := fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo
    ∃ u' : State, GuardedRunsLe regions image u u' (compRoundOffDiagCyc c) (compRoundOffDiagCyc c) ∧
      MemExcept u u' (fun a =>
        InRange a (m.zEntry c i 0) (m.zEntry c i 0 + 8 * (c.k * c.L_Z)) ∨
        InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      u'.pc = pcAt (base + 89) ∧ CRInv c m s0 u' ∧
      u'.getReg .x24 = BitVec.ofNat 64 i ∧ u'.getReg .x25 = BitVec.ofNat 64 (i + 1 + (d + 1)) ∧
      (∀ col < i + 1 + (d + 1), getS u' (m.zEntry c i col) c.L_Z =
        (compRoundRowAux c.L_res c.w_hi c.w_lo (d_fn i) (uhi_fn i) ulo_fn i (i + 1 + (d + 1))).1 col) ∧
      (∀ l, i ≤ l → l < i + 1 + (d + 1) → getS u' (m.eNegEntry c l) c.L_mul_lo =
        (compRoundRowAux c.L_res c.w_hi c.w_lo (d_fn i) (uhi_fn i) ulo_fn i (i + 1 + (d + 1))).2 l) := by
  dsimp only
  set d_fn := fun r => getS s0 (m.dEntry c r) c.L_u0
  set uhi_fn := fun r col => getS s0 (m.uHiEntry c r col) c.L_mu_hi
  set ulo_fn := fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo
  set j := i + 1 + d
  have hk := ctx.hc.hk_bound
  have hj_lt : j < c.k := by omega
  have hij : i < j := by omega
  let ModRow : Nat → Prop := fun a =>
    InRange a (m.zEntry c i 0) (m.zEntry c i 0 + 8 * (c.k * c.L_Z)) ∨
    InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)
  have hlt_jk : (u.getReg .x25).toNat < (u.getReg .x18).toNat := by
    rw [hsj_d, hinv_d.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj_lt
  obtain ⟨w0, rw0, hpw0, hmw0, hrw0⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_row (k := 33) (by decide) rfl (by omega) hpc_d) hpc_d hlt_jk
  have hinv_w0 := hinv_d.preserve_mem_eq hmw0 (fun r _ => hrw0 r)
  obtain ⟨w1, rw1, hpw1, hinv_w1, hsi_w1, hsj_w1, hm_w1, hu0_w1⟩ :=
    compRound_u0_hi ctx hinv_w0 hi hj_lt hpw0 ((hrw0 .x24).trans hsi_d) ((hrw0 .x25).trans hsj_d) (hfit.hu0 i hi j hj_lt hij)
  set e_fn := (compRoundRowAux c.L_res c.w_hi c.w_lo (d_fn i) (uhi_fn i) ulo_fn i j).2
  have he_w1 : ∀ l, i ≤ l → l < j → getS w1 (m.eNegEntry c l) c.L_mul_lo = e_fn l := fun l hl1 hl2 => by
    have hlk : l < c.k := by omega
    have he_le : c.offENeg + l * c.L_mul_lo + c.L_mul_lo ≤ c.offTmpA := by
      have : (l + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hlk
      rw [Nat.succ_mul] at this; unfold CompRoundCfg.offENeg CompRoundCfg.offTmpA; omega
    exact ((getS_congr_ptr fun w hw => hm_w1.rdW_eq (by have := (ctx.hm.eNegEntry_buf hlk).lt_pow64; omega) (by unfold CompRoundMem.eNegEntry CompRoundMem.tmpAPtr; omega)).trans
      (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmw0])).trans (hE_d l hl1 hl2)
  obtain ⟨w2, rw2, hpw2, hinv_w2, hsi_w2, hsj_w2, hm_w2, hacc_w2⟩ :=
    compRound_inner_mac ctx hinv_w1 hi hj_lt hij hpw1 hsi_w1 hsj_w1 e_fn he_w1 (hfit.hacc i hi j hj_lt hij)
  have hu0_w2 : getS w2 (m.u0Ptr c) c.L_u0 = roundShiftWords (d_fn i * uhi_fn i j) c.w_hi :=
    (getS_congr_ptr fun w hw => hm_w2.rdW_eq (by have := ctx.hm.u0_buf.lt_pow64; omega) (by
      intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        dsimp only [CompRoundMem.u0Ptr, CompRoundMem.tmpBPtr, CompRoundMem.accPtr, CompRoundMem.prodLoPtr, CompRoundCfg.offProdLo, CompRoundCfg.offAcc, CompRoundCfg.offU0, CompRoundCfg.offProdHi] at * <;> omega)).trans hu0_w1
  obtain ⟨w3, rw3, hpw3, hinv_w3, hsi_w3, hsj_w3, hm_w3, hZ_w3, hE_w3⟩ :=
    compRound_combine_split ctx hinv_w2 hi hj_lt hpw2 hsi_w2 hsj_w2 _ _ hu0_w2 hacc_w2
      (hfit.hcorr i hi j hj_lt hij) (hfit.hucur i hi j hj_lt hij)
  have hmem_step : MemExcept u w3 ModRow := by
    have hm01 : MemExcept w0 w1 ModRow := MemExcept.of_memOnlyIn hm_w1 fun _ h1 h2 => Or.inr (by
      unfold CompRoundMem.tmpAPtr CompRoundMem.u0Ptr CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords at *; exact ⟨by omega, by omega⟩)
    have hm12 : MemExcept w1 w2 ModRow := hm_w2.mono fun _ h => Or.inr (by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        dsimp only [CompRoundMem.tmpBPtr, CompRoundMem.accPtr, CompRoundMem.prodLoPtr, CompRoundCfg.offProdLo, CompRoundCfg.offAcc, CompRoundCfg.offU0, CompRoundCfg.offProdHi, CompRoundCfg.offTmpB, CompRoundCfg.offTmpA, CompRoundCfg.scratchWords] at * <;> exact ⟨by omega, by omega⟩)
    have hm23 : MemExcept w2 w3 ModRow := hm_w3.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; have := c.offUCur_add_eq; unfold CompRoundMem.corrPtr CompRoundMem.uCurPtr at *; exact ⟨by omega, by omega⟩
      · left; unfold CompRoundMem.zEntry at h1 h2 ⊢
        have hlo : (i * c.k + 0) * c.L_Z ≤ (i * c.k + j) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
        have hhi : (i * c.k + j) * c.L_Z + c.L_Z ≤ (i * c.k + 0) * c.L_Z + c.k * c.L_Z := by
          rw [Nat.add_zero, ← Nat.succ_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_Z (by omega)
        exact ⟨by omega, by omega⟩
      · right; unfold CompRoundMem.eNegEntry at h1 h2
        have he : c.offENeg + j * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
          have : (j + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hj_lt
          rw [Nat.succ_mul] at this; unfold CompRoundCfg.offENeg CompRoundCfg.scratchWords; omega
        exact ⟨by omega, by omega⟩
    exact (((MemExcept.of_mem_eq hmw0 ModRow).trans hm01).trans hm12).trans hm23
  have hmul_le : (j - i) * compRoundAccStepCyc c ≤ c.k * compRoundAccStepCyc c := Nat.mul_le_mul_right _ (by omega)
  have hrun := (((GuardedRunsLe.of_exact rw0).thenDo rw1).thenDo rw2).thenDo rw3
  refine ⟨w3, hrun.mono (by unfold compRoundOffDiagCyc; omega) (by unfold compRoundOffDiagCyc; omega),
    hmem_step, hpw3, hinv_w3, hsi_w3, by rw [hsj_w3, Nat.add_assoc], ?_, ?_⟩
  · intro col hcol
    rw [show i + 1 + (d + 1) = j + 1 by omega] at hcol ⊢
    dsimp only [compRoundRowAux]; simp only [show ¬(j < i) by omega, show j ≠ i by omega, ↓reduceIte]
    by_cases hcj : col = j
    · subst hcj; simp only [↓reduceIte]; exact hZ_w3
    · simp only [hcj, ↓reduceIte]
      have hdisj_zc : m.zEntry c i col + 8 * c.L_Z ≤ m.zEntry c i j := by
        unfold CompRoundMem.zEntry
        have : (i * c.k + col + 1) * c.L_Z ≤ (i * c.k + j) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
        rw [Nat.succ_mul] at this; omega
      have hdisj_zs : m.zEntry c i col + 8 * c.L_Z ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.zEntry c i col := by
        have hz1 : (i * c.k + col + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
          have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
          exact Nat.mul_le_mul_right c.L_Z (by omega)
        rw [Nat.succ_mul] at hz1
        rcases ctx.hm.hdisj_zscr with h | h <;> [left; right] <;> unfold CompRoundMem.zEntry at * <;> omega
      have hzc_eq : getS w3 (m.zEntry c i col) c.L_Z = getS u (m.zEntry c i col) c.L_Z := by
        refine getS_congr_ptr fun w hw => ?_
        have hlt64 : m.zEntry c i col + 8 * w < 2 ^ 64 := by have := (ctx.hm.zEntry_buf hi (show col < c.k by omega)).lt_pow64; omega
        rw [hm_w3.rdW_eq hlt64 (by
              intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := c.offUCur_add_eq; unfold CompRoundMem.corrPtr CompRoundMem.uCurPtr at *; rcases hdisj_zs with h' | h' <;> omega
              · omega
              · have he1 : c.offENeg + j * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
                  have : (j + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hj_lt
                  rw [Nat.succ_mul] at this; unfold CompRoundCfg.offENeg CompRoundCfg.scratchWords; omega
                unfold CompRoundMem.eNegEntry at *; rcases hdisj_zs with h' | h' <;> omega),
            hm_w2.rdW_eq hlt64 (by
              intro h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                dsimp only [CompRoundMem.tmpBPtr, CompRoundMem.accPtr, CompRoundMem.prodLoPtr, CompRoundCfg.offProdLo, CompRoundCfg.offAcc, CompRoundCfg.offU0, CompRoundCfg.offProdHi, CompRoundCfg.offTmpB, CompRoundCfg.offTmpA, CompRoundCfg.scratchWords] at * <;>
                rcases hdisj_zs with h' | h' <;> omega),
            hm_w1.rdW_eq hlt64 (by unfold CompRoundMem.tmpAPtr CompRoundMem.u0Ptr CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB CompRoundCfg.offTmpA CompRoundCfg.scratchWords at *; rcases hdisj_zs with h' | h' <;> omega)]
        unfold rdW MachineState.getMem; rw [hmw0]
      exact hzc_eq.trans (hZ_d col (by omega))
  · intro l hl1 hl2
    rw [show i + 1 + (d + 1) = j + 1 by omega] at hl2 ⊢
    dsimp only [compRoundRowAux]; simp only [show ¬(j < i) by omega, show j ≠ i by omega, ↓reduceIte]
    by_cases hlj : l = j
    · subst hlj; simp only [↓reduceIte]; exact hE_w3
    · simp only [hlj, ↓reduceIte]
      have hlk : l < c.k := by omega
      have he_le : c.offENeg + l * c.L_mul_lo + c.L_mul_lo ≤ c.offTmpA := by
        have : (l + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hlk
        rw [Nat.succ_mul] at this; unfold CompRoundCfg.offENeg CompRoundCfg.offTmpA; omega
      have he_lj : m.eNegEntry c l + 8 * c.L_mul_lo ≤ m.eNegEntry c j := by
        unfold CompRoundMem.eNegEntry
        have : (l + 1) * c.L_mul_lo ≤ j * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo (by omega)
        rw [Nat.succ_mul] at this; omega
      have hdisj_ez : m.eNegEntry c l + 8 * c.L_mul_lo ≤ m.zEntry c i j ∨ m.zEntry c i j + 8 * c.L_Z ≤ m.eNegEntry c l := by
        have hz1 : (i * c.k + j + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
          have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
          exact Nat.mul_le_mul_right c.L_Z (by omega)
        rw [Nat.succ_mul] at hz1
        have hsw' : c.offTmpA ≤ c.scratchWords := by unfold CompRoundCfg.offTmpA CompRoundCfg.scratchWords; omega
        rcases ctx.hm.hdisj_zscr with h | h <;> [right; left] <;> unfold CompRoundMem.zEntry CompRoundMem.eNegEntry at * <;> omega
      have hel_eq : getS w3 (m.eNegEntry c l) c.L_mul_lo = getS w1 (m.eNegEntry c l) c.L_mul_lo := by
        refine getS_congr_ptr fun w hw => ?_
        have hlt64 : m.eNegEntry c l + 8 * w < 2 ^ 64 := by have := (ctx.hm.eNegEntry_buf hlk).lt_pow64; omega
        rw [hm_w3.rdW_eq hlt64 (by
              intro h; rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
              · unfold CompRoundMem.eNegEntry CompRoundMem.corrPtr CompRoundCfg.offCorr CompRoundCfg.offProdLo CompRoundCfg.offAcc CompRoundCfg.offU0 CompRoundCfg.offProdHi CompRoundCfg.offTmpB at *; omega
              · rcases hdisj_ez with h' | h' <;> omega
              · omega),
            hm_w2.rdW_eq hlt64 (by
              intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
                dsimp only [CompRoundMem.eNegEntry, CompRoundMem.tmpBPtr, CompRoundMem.accPtr, CompRoundMem.prodLoPtr, CompRoundCfg.offProdLo, CompRoundCfg.offAcc, CompRoundCfg.offU0, CompRoundCfg.offProdHi, CompRoundCfg.offTmpB] at * <;> omega)]
      exact hel_eq.trans (he_w1 l hl1 (by omega))

/-- Complete row `i` execution (`57 -> 175 -> 57`, incrementing `i` to `i + 1`). -/
private theorem compRound_row_step {regions image base c m s0 st i}
    (ctx : CRCtx regions image base c m s0) (inv : CRInv c m s0 st)
    (hi : i < c.k) (hpc : st.pc = pcAt (base + 57))
    (hsi : st.getReg .x24 = BitVec.ofNat 64 i)
    (hfit : CompRoundFit c
      (fun r => getS s0 (m.dEntry c r) c.L_u0)
      (fun r col => getS s0 (m.uHiEntry c r col) c.L_mu_hi)
      (fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo)) :
    let d_fn := fun r => getS s0 (m.dEntry c r) c.L_u0
    let uhi_fn := fun r col => getS s0 (m.uHiEntry c r col) c.L_mu_hi
    let ulo_fn := fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo
    ∃ sf : State, GuardedRunsLe regions image st sf (compRoundRowCyc c) (compRoundRowCyc c) ∧
      sf.pc = pcAt (base + 57) ∧ CRInv c m s0 sf ∧
      sf.getReg .x24 = BitVec.ofNat 64 (i + 1) ∧
      MemExcept st sf (fun a =>
        InRange a (m.zEntry c i 0) (m.zEntry c i 0 + 8 * (c.k * c.L_Z)) ∨
        InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)) ∧
      (∀ j < c.k, getS sf (m.zEntry c i j) c.L_Z = compRoundZRef c d_fn uhi_fn ulo_fn i j) := by
  dsimp only
  set d_fn := fun r => getS s0 (m.dEntry c r) c.L_u0
  set uhi_fn := fun r col => getS s0 (m.uHiEntry c r col) c.L_mu_hi
  set ulo_fn := fun r col => getS s0 (m.uLoEntry c r col) c.L_mu_lo
  have hk := ctx.hc.hk_bound
  let ModRow : Nat → Prop := fun a =>
    InRange a (m.zEntry c i 0) (m.zEntry c i 0 + 8 * (c.k * c.L_Z)) ∨
    InRange a m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)
  have hlt_ik : (st.getReg .x24).toNat < (st.getReg .x18).toNat := by
    rw [hsi, inv.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
  obtain ⟨s1, r1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_sub ctx.sl_row (k := 1) (by decide) rfl (by omega) hpc) hpc hlt_ik
  have hinv1 := inv.preserve_mem_eq hm1 (fun r _ => hr1 r)
  obtain ⟨s2, r2, hp2, hinv2, hsi2, hm2, hzero2⟩ := compRound_zero_lower ctx hinv1 hi hp1 ((hr1 .x24).trans hsi)
  obtain ⟨s3, r3, hp3, hinv3, hsi3, hm3, hZdiag, hENeg_i⟩ := compRound_diag_step ctx hinv2 hi hp2 hsi2 (hfit.hdiag_z i hi)
  obtain ⟨s4, r4, hp4, hm4, hx25_4, hr4⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_row (k := 32) (by decide) rfl (by omega) hp3) hp3 (by decide) hsi3 (by decide)
  have hinv4 := hinv3.preserve_mem_eq hm4 (fun r hr => hr4 r (cr_ne_loop' hr).2.1)
  have hmem_pre : MemExcept st s4 ModRow := by
    have h12 : MemExcept s1 s2 ModRow := MemExcept.of_memOnlyIn hm2 fun _ ha1 ha2 => Or.inl (by
      unfold CompRoundMem.zEntry at ha1 ha2 ⊢
      have : (i * c.k + i) * c.L_Z ≤ (i * c.k + 0) * c.L_Z + c.k * c.L_Z := by
        rw [Nat.add_zero, ← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_Z (by omega)
      exact ⟨ha1, by omega⟩)
    have h23 : MemExcept s2 s3 ModRow := hm3.mono fun _ ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; unfold CompRoundMem.zEntry at h1 h2 ⊢
        have hlo : (i * c.k + 0) * c.L_Z ≤ (i * c.k + i) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
        have hhi : (i * c.k + i) * c.L_Z + c.L_Z ≤ (i * c.k + 0) * c.L_Z + c.k * c.L_Z := by
          rw [Nat.add_zero, ← Nat.succ_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right c.L_Z (by omega)
        exact ⟨by omega, by omega⟩
      · right; unfold CompRoundMem.eNegEntry at h1 h2
        have he : c.offENeg + i * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
          have : (i + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hi
          rw [Nat.succ_mul] at this; unfold CompRoundCfg.offENeg CompRoundCfg.scratchWords; omega
        exact ⟨by omega, by omega⟩
    exact (((MemExcept.of_mem_eq hm1 ModRow).trans h12).trans h23).trans (MemExcept.of_mem_eq hm4 ModRow)
  let JInv : Nat → State → Prop := fun d u =>
    u.pc = pcAt (base + 89) ∧ CRInv c m s0 u ∧
    u.getReg .x24 = BitVec.ofNat 64 i ∧ u.getReg .x25 = BitVec.ofNat 64 (i + 1 + d) ∧
    (∀ col < i + 1 + d, getS u (m.zEntry c i col) c.L_Z =
      (compRoundRowAux c.L_res c.w_hi c.w_lo (d_fn i) (uhi_fn i) ulo_fn i (i + 1 + d)).1 col) ∧
    (∀ l, i ≤ l → l < i + 1 + d → getS u (m.eNegEntry c l) c.L_mul_lo =
      (compRoundRowAux c.L_res c.w_hi c.w_lo (d_fn i) (uhi_fn i) ulo_fn i (i + 1 + d)).2 l)
  have hj_init : JInv 0 s4 := by
    refine ⟨hp4, hinv4, (hr4 .x24 (by decide)).trans hsi3, by rw [Nat.add_zero]; exact hx25_4, ?_, ?_⟩
    · intro col hcol
      rw [Nat.add_zero] at hcol ⊢
      dsimp only [compRoundRowAux]; simp only [lt_irrefl, ↓reduceIte]
      by_cases hci : col = i
      · subst hci; simp only [↓reduceIte]
        exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm4]).trans hZdiag
      · simp only [hci, ↓reduceIte]
        have hlt : col < i := by omega
        rw [(compRoundRowAux_zero_of_lt c.L_res c.w_hi c.w_lo (d_fn i) (uhi_fn i) ulo_fn i i col (Or.inl hlt)).1]
        have hdisj_zc : m.zEntry c i col + 8 * c.L_Z ≤ m.zEntry c i i := by
          unfold CompRoundMem.zEntry
          have : (i * c.k + col + 1) * c.L_Z ≤ (i * c.k + i) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
          rw [Nat.succ_mul] at this; omega
        have hdisj_ze : m.zEntry c i col + 8 * c.L_Z ≤ m.eNegEntry c i ∨ m.eNegEntry c i + 8 * c.L_mul_lo ≤ m.zEntry c i col := by
          have hz1 : (i * c.k + col + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
            have : (i + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k hi; rw [Nat.succ_mul] at this
            exact Nat.mul_le_mul_right c.L_Z (by omega)
          rw [Nat.succ_mul] at hz1
          have he1 : c.offENeg + i * c.L_mul_lo + c.L_mul_lo ≤ c.scratchWords := by
            have : (i + 1) * c.L_mul_lo ≤ c.k * c.L_mul_lo := Nat.mul_le_mul_right c.L_mul_lo hi
            rw [Nat.succ_mul] at this; unfold CompRoundCfg.offENeg CompRoundCfg.scratchWords; omega
          rcases ctx.hm.hdisj_zscr with h | h <;> [left; right] <;> unfold CompRoundMem.zEntry CompRoundMem.eNegEntry at * <;> omega
        exact ((getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm4]).trans
          (getS_congr_ptr fun w hw => hm3.rdW_eq (by have := (ctx.hm.zEntry_buf hi (show col < c.k by omega)).lt_pow64; omega) (by
            intro h; rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · omega
            · rcases hdisj_ze with h' | h' <;> omega))).trans (hzero2 col hlt)
    · intro l hl1 hl2
      rw [Nat.add_zero] at hl2 ⊢
      have hli : l = i := by omega
      subst hli; dsimp only [compRoundRowAux]; simp only [lt_irrefl, ↓reduceIte]
      exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm4]).trans hENeg_i
  obtain ⟨s5, rjloop, hmjloop, hp5, hinv5, hsi5, hsj5, hZ5, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b ModRow) (fun u => MemExcept.refl u ModRow)
      (fun _ _ _ => MemExcept.trans) (c.k - (i + 1))
      (fun d u hd ⟨hpc_d, hinv_d, hsi_d, hsj_d, hZ_d, hE_d⟩ =>
        compRound_offdiag_step ctx hinv_d hi hd hpc_d hsi_d hsj_d hfit hZ_d hE_d) hj_init
  have hge_jk : (s5.getReg .x18).toNat ≤ (s5.getReg .x25).toNat := by
    rw [hsj5, hinv5.hs2, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_row (k := 33) (by decide) rfl (by omega) hp5) hp5 hge_jk (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpe1, hme1, hx24_e1, hre1⟩ := step_addi_nat_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 26) (by decide) rfl (by omega) hpe0) hpe0 (by decide) ((hre0 .x24).trans hsi5) (by decide)
  obtain ⟨sf, rsf, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_sub ctx.sl_comb (k := 27) (by decide) rfl (by omega) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  have hm_end : sf.mem = s5.mem := hmf.trans (hme1.trans hme0)
  have hinv_sf := hinv5.preserve_mem_eq hm_end (fun r hr => (hrf r).trans ((hre1 r (cr_ne_loop' hr).1).trans (hre0 r)))
  have hml1 : i * (16 + 6 * c.L_Z) ≤ c.k * (16 + 6 * c.L_Z) := Nat.mul_le_mul_right _ hi.le
  have hml2 : (c.k - (i + 1)) * compRoundOffDiagCyc c ≤ c.k * compRoundOffDiagCyc c := Nat.mul_le_mul_right _ (by omega)
  have hrun := (((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    rjloop).thenDo (GuardedRunsLe.of_exact ((re0.thenDo re1).thenDo rsf))
  exact ⟨sf, hrun.mono (by unfold compRoundRowCyc; omega) (by unfold compRoundRowCyc; omega),
    hpf, hinv_sf, (hrf .x24).trans hx24_e1,
    (hmem_pre.trans hmjloop).trans (MemExcept.of_mem_eq hm_end ModRow),
    fun j hj => by
      have hkeq : i + 1 + (c.k - (i + 1)) = c.k := by omega
      have hz := hZ5 j (by omega); rw [hkeq] at hz
      exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_end]).trans hz⟩

/-- **Master Relocatable Spec for Shared `compRoundTriCode` (365 instrs):**
Computes exact upper-triangular High/Low-split compensated rounding `Z` for ANY valid `CompRoundCfg`
(Primal, Dual Mode A, or Dual Mode B), preserving ALL `IsCalleeSaved` (`ra, s0..s11`) and touching
ONLY `m.ModRange c` (`z_ptr` and `scratch_ptr`). -/
theorem compRoundTri_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : CompRoundCfg} {m : CompRoundMem} {s0 : State}
    (hslice : SliceAt image base compRoundTriCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + compRoundTriCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hfit : CompRoundFit c
      (fun i => getS s0 (m.dEntry c i) c.L_u0)
      (fun i j => getS s0 (m.uHiEntry c i j) c.L_mu_hi)
      (fun i j => getS s0 (m.uLoEntry c i j) c.L_mu_lo)) :
    let d_fn := fun i => getS s0 (m.dEntry c i) c.L_u0
    let uhi_fn := fun i j => getS s0 (m.uHiEntry c i j) c.L_mu_hi
    let ulo_fn := fun i j => getS s0 (m.uLoEntry c i j) c.L_mu_lo
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (compRoundTotalCyc c) (compRoundTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i < c.k, ∀ j < c.k,
        getS sf (m.zEntry c i j) c.L_Z = compRoundZRef c d_fn uhi_fn ulo_fn i j) := by
  dsimp only
  set d_fn := fun i => getS s0 (m.dEntry c i) c.L_u0
  set uhi_fn := fun i j => getS s0 (m.uHiEntry c i j) c.L_mu_hi
  set ulo_fn := fun i j => getS s0 (m.uLoEntry c i j) c.L_mu_lo
  have ctx : CRCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, by rw [compRoundTriCode_length] at hbase; exact hbase⟩
  have hk := hc.hk_bound
  obtain ⟨p1, rp1, hpp1, hinv1⟩ := compRound_prologue ctx hpc hx10
  obtain ⟨p2, rp2, hpp2, hmp2, hx24_p2, hrp2⟩ :=
    step_li12_ex (regions := regions) (fetch_sub ctx.sl_row (k := 0) (by decide) rfl (by omega) hpp1) hpp1 (by decide)
  rw [sext12_zero] at hx24_p2
  have hinv2 := hinv1.preserve_mem_eq hmp2 (fun r hr => hrp2 r (cr_ne_loop' hr).1)
  let IInv : Nat → State → Prop := fun i u =>
    u.pc = pcAt (base + 57) ∧ CRInv c m s0 u ∧
    u.getReg .x24 = BitVec.ofNat 64 i ∧
    (∀ r < i, ∀ col < c.k, getS u (m.zEntry c r col) c.L_Z = compRoundZRef c d_fn uhi_fn ulo_fn r col)
  have hi_init : IInv 0 p2 := ⟨hpp2, hinv2, hx24_p2, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  have hi_step : ∀ i u, i < c.k → IInv i u →
      ∃ u', GuardedRunsLe regions image u u' (compRoundRowCyc c) (compRoundRowCyc c) ∧
        MemExcept u u' (m.ModRange c) ∧ IInv (i + 1) u' := by
    intro i u hi ⟨hpc_i, hinv_i, hsi_i, hZ_i⟩
    obtain ⟨u', ru', hpc', hinv', hsi', hmem', hZ_row⟩ := compRound_row_step ctx hinv_i hi hpc_i hsi_i hfit
    have hmem_mod : MemExcept u u' (m.ModRange c) := hmem'.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; unfold CompRoundMem.zEntry at h1 h2
        have : (i * c.k + 0) * c.L_Z + c.k * c.L_Z ≤ c.k * c.k * c.L_Z := by
          rw [Nat.add_zero, ← Nat.add_mul, ← Nat.succ_mul]
          exact Nat.mul_le_mul_right c.L_Z (Nat.mul_le_mul_right c.k hi)
        exact ⟨by omega, by omega⟩
      · exact Or.inr ⟨h1, h2⟩
    refine ⟨u', ru', hmem_mod, hpc', hinv', hsi', fun r hr col hcol => ?_⟩
    by_cases hri : r = i
    · subst hri; exact hZ_row col hcol
    · have hrlt : r < i := by omega
      have hdisj_zr : m.zEntry c r col + 8 * c.L_Z ≤ m.zEntry c i 0 := by
        unfold CompRoundMem.zEntry
        have h1 : (r + 1) * c.k ≤ i * c.k := Nat.mul_le_mul_right c.k hrlt; rw [Nat.succ_mul] at h1
        have h2 : (r * c.k + col + 1) * c.L_Z ≤ (i * c.k + 0) * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega)
        rw [Nat.succ_mul] at h2; omega
      have hdisj_zs : m.zEntry c r col + 8 * c.L_Z ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.zEntry c r col := by
        have hz1 : (r * c.k + col + 1) * c.L_Z ≤ c.k * c.k * c.L_Z := by
          have : (r + 1) * c.k ≤ c.k * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this
          exact Nat.mul_le_mul_right c.L_Z (by omega)
        rw [Nat.succ_mul] at hz1
        rcases hm.hdisj_zscr with h | h <;> [left; right] <;> unfold CompRoundMem.zEntry at * <;> omega
      exact (getS_congr_ptr fun w hw => hmem'.rdW_eq (by have := (hm.zEntry_buf (show r < c.k by omega) hcol).lt_pow64; omega) (by
        intro h; rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · omega
        · rcases hdisj_zs with h' | h' <;> omega)).trans (hZ_i r hrlt col hcol)
  obtain ⟨p3, rloop, _, hpp3, hinv3, hsi3, hZ3⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemExcept a b (m.ModRange c))
      (fun u => MemExcept.refl u _) (fun _ _ _ => MemExcept.trans) c.k hi_step hi_init
  have hge_ik : (p3.getReg .x18).toNat ≤ (p3.getReg .x24).toNat := by
    rw [hsi3, hinv3.hs2, bv64_toNat_eq (by omega)]
  obtain ⟨p4, rp4, hpp4, hmp4, hrp4⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_sub ctx.sl_row (k := 1) (by decide) rfl (by omega) hpp3) hpp3 hge_ik
      (pcAt_br base (by omega) (by decide) (by decide))
  have hinv4 := hinv3.preserve_mem_eq hmp4 (fun r _ => hrp4 r)
  obtain ⟨sf, rsf, hpf, hmf, hcsf⟩ := compRound_epilogue ctx hinv4 hret hra hpp4
  have hrun := ((((rp1.thenDo (GuardedRunsLe.of_exact rp2)).thenDo rloop).thenDo
    (GuardedRunsLe.of_exact rp4)).thenDo rsf)
  exact ⟨sf, hrun.mono (by unfold compRoundTotalCyc; omega) (by unfold compRoundTotalCyc; omega),
    hpf, hcsf, hinv4.hmod.trans (MemExcept.of_mem_eq hmf _),
    fun i hi j hj => (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmp4]).trans (hZ3 i hi j hj)⟩

/-- **End-to-End Algebraic Matrix Spec for `compRoundTriCode`:**
Connects the RV64IM execution output `Z` directly to the matrix decomposition
`castIntMatrix Z = (1 + F_round) * (Matrix.diagonal d_real * U_hi) + E_acc`! -/
theorem compRoundTri_matrix_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : CompRoundCfg} {m : CompRoundMem} {s0 : State}
    (hslice : SliceAt image base compRoundTriCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + compRoundTriCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hfit : CompRoundFit c
      (fun i => getS s0 (m.dEntry c i) c.L_u0)
      (fun i j => getS s0 (m.uHiEntry c i j) c.L_mu_hi)
      (fun i j => getS s0 (m.uLoEntry c i j) c.L_mu_lo))
    (hd_pos : ∀ i : Fin c.k, 0 < getS s0 (m.dEntry c i.val) c.L_u0)
    (U_hi : Square c.k) (hU_tri : U_hi.IsUpperTriangular) (hU_diag : ∀ i : Fin c.k, U_hi i i = 1)
    (hU_hi_eq : ∀ i j : Fin c.k, i < j →
      U_hi i j = (getS s0 (m.uHiEntry c i.val j.val) c.L_mu_hi : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)) :
    let scale_r : ℝ := (2 : ℝ) ^ (64 * c.L_res)
    let d_fn := fun i => getS s0 (m.dEntry c i) c.L_u0
    let uhi_fn := fun i j => getS s0 (m.uHiEntry c i j) c.L_mu_hi
    let ulo_fn := fun i j => getS s0 (m.uLoEntry c i j) c.L_mu_lo
    let d_real : Fin c.k → ℝ := fun i => (d_fn i.val : ℝ) / scale_r
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (compRoundTotalCyc c) (compRoundTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      let Z : IntMatrix c.k := Matrix.of fun i j => getS sf (m.zEntry c i.val j.val) c.L_Z
      let F_round : Square c.k := Matrix.of fun i j =>
        (-(compRoundENegRef c d_fn uhi_fn ulo_fn i.val j.val : ℝ) / scale_r) / d_real j
      let E_acc : Square c.k := castIntMatrix Z - (1 + F_round) * (Matrix.diagonal d_real * U_hi)
      Z.IsUpperTriangular ∧
      F_round.IsUpperTriangular ∧
      (∀ i j : Fin c.k, |F_round i j| ≤ 1 / (2 * d_real j)) ∧
      (∀ i j : Fin c.k, j ≤ i → E_acc i j = 0) ∧
      (∀ i j : Fin c.k, i < j →
        |E_acc i j| ≤ 1 / scale_r +
          (1 / 2) * ∑ l ∈ Finset.Ico i.val j.val,
            |(ulo_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_lo) -
             (uhi_fn l j.val : ℝ) / (2 : ℝ) ^ (64 * c.w_hi)|) := by
  obtain ⟨sf, hrun, hpf, hcsf, hmod, hZ⟩ :=
    compRoundTri_spec hslice hc hm hdesc hbase hret hpc hra hx10 hfit
  have hZ_eq : (Matrix.of fun i j : Fin c.k => getS sf (m.zEntry c i.val j.val) c.L_Z) =
      (Matrix.of fun i j : Fin c.k => compRoundZRef c
        (fun i => getS s0 (m.dEntry c i) c.L_u0)
        (fun i j => getS s0 (m.uHiEntry c i j) c.L_mu_hi)
        (fun i j => getS s0 (m.uLoEntry c i j) c.L_mu_lo) i.val j.val) := by
    ext i j; exact hZ i.val i.isLt j.val j.isLt
  refine ⟨sf, hrun, hpf, hcsf, hmod, ?_⟩
  dsimp only
  rw [hZ_eq]
  exact compRoundZRef_matrix_decomp c hc _ _ _ hd_pos U_hi hU_tri hU_diag hU_hi_eq

end Compressor.Primal
