import Submission.LLLProof
import Submission.Hermite4

/-!
# v3 Hyper-Fast Pure 4D Prefix Bareiss-LLL (delta=1/3) Output Copy and End-to-End Certificate Proof

Opaque-state RV64IM verification (`W = 715618`, `S = 29248`, `γ = 2299282701/356620609`).
-/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

/-! ## Execution Halting & 64-Bit Signed Helpers -/

theorem instructionCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  cases i with
  | base op => cases op <;> simp [instructionCycles]
  | word op _ _ _ => cases op <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

theorem execute_unfinished_steps_le_cycles (image : Image) (regions : Option MemoryRegions) (n : Nat) :
    ∀ s : State, (execute image n s regions).exit = .unfinished → n ≤ (execute image n s regions).cycles := by
  induction n with
  | zero => intro s _; simp [execute]
  | succ m ih =>
    intro s h
    unfold execute at h ⊢
    rcases hfetch : fetch image s with _ | instr
    · simp [hfetch, fetchFault] at h; split_ifs at h <;> cases h
    · by_cases hec : instr = .base .ECALL
      · subst hec; simp [hfetch, haltResult] at h; split_ifs at h <;> cases h
      · have hmatch : ∀ {α : Type} (a b : α) (f : Instruction → α),
            (match some instr with | none => a | some (.base .ECALL) => b | some i => f i) = f instr := by
          intro α a b f; cases instr with
          | base op => cases op with | ECALL => exact absurd rfl hec | _ => rfl
          | word _ _ _ _ => rfl
          | sraiw _ _ _ => rfl
        simp only [hfetch, hmatch] at h ⊢
        rcases hmem : instructionMemoryAllowed regions image s instr with _ | _
        · simp [hmem] at h
        · simp only [hmem] at h ⊢
          rcases hord : ordinaryStep s instr with _ | next
          · simp [hord] at h
          · simp only [hord, Execution.charge] at h ⊢
            have h1 := ih next h; have h2 := instructionCycles_pos instr; omega

theorem GuardedRuns.steps_le_cycles {regions : MemoryRegions} {image : Image}
    {start finish : State} {steps cycles : Nat}
    (h : GuardedRuns regions image start finish steps cycles) : steps ≤ cycles := by
  have h0 := h 0
  simp only [Nat.add_zero, execute, Execution.charge] at h0
  have hex : (execute image steps start (some regions)).exit = .unfinished := by rw [h0]
  have hle := execute_unfinished_steps_le_cycles image (some regions) steps start hex
  rw [h0] at hle
  simpa using hle

theorem RunsWithin.halt_at_ecall {regions : MemoryRegions} {s_start s_end : State} {maxC W : Nat}
    (hrun : RunsWithin regions Prog.image s_start s_end maxC)
    (hW : maxC + 1 ≤ W)
    (hpc : s_end.pc = pcOf 257)
    (ht0 : s_end.getReg .x5 = 1#64)
    (ha0 : s_end.getReg .x10 = 0#64) :
    let res := execute Prog.image W s_start (some regions)
    res.exit = .success ∧ res.state = s_end ∧ res.cycles ≤ W := by
  rcases hrun with ⟨steps, cycles, hcyc, hguard⟩
  have hsc : steps ≤ cycles := GuardedRuns.steps_le_cycles hguard
  have hextra : W = steps + ((W - steps - 1) + 1) := by omega
  have hhalt := hguard.halt_success (Prog.f_257 s_end hpc) ht0 ha0 (W - steps - 1)
  dsimp only
  rw [hextra, hhalt]
  dsimp only
  exact ⟨rfl, rfl, by omega⟩

/-! ## Stage 6: Output Copy Loop & HALT (`248..257`) -/

private theorem out_copy_loop {regions : MemoryRegions} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk4 : k ≤ 4) (rem : Nat) :
    ∀ {s : State} (i : Nat),
      i + rem = k → 1 ≤ rem →
      s.pc = pcOf 249 →
      s.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * i) →
      s.getReg .x6 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * i) →
      (∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) →
      ∃ s', RunsWithin regions Prog.image s s' (6 * rem) ∧
        s'.pc = pcOf 255 ∧
        (∀ r : Fin k, i ≤ r.val → s'.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) ∧
        MemEqOutside s s' (outBase + 8 * i) (outBase + 8 * k) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  rcases hsrc_slot with ⟨s0', off', hlay', hsrc_eq, hoff_al, hoff_hi⟩
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rr ih =>
    intro s i hir _ hpc ht0 ht1 hs1 hs2 hv
    have hi_lt : i < k := by omega
    have hsrc_acc : accessValid (BitVec.ofNat 64 (srcPtr + 8 * i)) 8 = true ∧
        regions.permits Prog.image (BitVec.ofNat 64 (srcPtr + 8 * i)).toNat 8 false = true := by
      have h := scratch_access_ok (image := Prog.image) hlay' (off := off' + 8 * i) (by omega) (by omega)
      rw [hsrc_eq, show s0' + off' + 8 * i = s0' + (off' + 8 * i) by omega]; exact ⟨h.1, h.2 false⟩
    have hout_acc : accessValid (BitVec.ofNat 64 (outBase + 8 * i)) 8 = true ∧
        regions.permits Prog.image (BitVec.ofNat 64 (outBase + 8 * i)).toNat 8 true = true := by
      have hto : (BitVec.ofNat 64 (outBase + 8 * i)).toNat = outBase + 8 * i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
      refine ⟨?_, ?_⟩
      · simp only [accessValid, rangeValid, MEMORY_BYTES, hto, Bool.and_eq_true, decide_eq_true_eq]
        unfold Prog.SCRATCH_BYTES at hs0_lt; omega
      · simp only [MemoryRegions.permits, regionContains, hout_base, hto, Bool.or_eq_true, decide_eq_true_eq]
        left; left; right; omega
    rcases step_ld (Prog.f_249 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact hsrc_acc.1)
      (by rw [ht0, bv64_add_zero]; exact hsrc_acc.2) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht2_1 : s1.getReg .x7 = BitVec.ofInt 64 (v ⟨i, by omega⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; exact hv ⟨i, by omega⟩ hi_lt
    rcases step_sd (Prog.f_250 s1 hpc1) hpc1 (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.1)
      (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.2)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero, ht2_1] at hm2_eq
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero] at hm2_ne
    rcases step_addi (regions := regions) (Prog.f_251 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * (i + 1)) := by
      rw [hrd3 (by decide), hreg2, hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_252 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hs2_4 : s4.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * (i + 1)) := by
      rw [hrd4 (by decide), hfr3 .x18 (by decide), hreg2, hfr1 .x18 (by decide), hs2, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_253 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 (i + 1) := by
      rw [hrd5 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), hreg2, hfr1 .x6 (by decide), ht1, bv64_add_one]
    have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by
      rw [hfr5 .x9 (by decide), hfr4 .x9 (by decide), hfr3 .x9 (by decide), hreg2, hfr1 .x9 (by decide), hs1]
    have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hmo5 : MemEqOutside s s5 (outBase + 8 * i) (outBase + 8 * (i + 1)) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (outBase + 8 * i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
      rw [getMem_of_mem_eq hm5_2, hm2_ne a hne, getMem_of_mem_eq hm1]
    cases rr with
    | zero =>
      have hik : i + 1 = k := by omega
      have hge : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = false := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [hik]
      rcases step_blt_false (regions := regions) (Prog.f_254 s5 hpc5) hpc5 hge with ⟨sf, hrf, hpcf, hmf, _⟩
      refine ⟨sf, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hrf).mono (by decide), hpcf,
        fun r hr => by
          have hri : r.val = i := by omega
          simp only [MachineState.getMem, hmf, hm5_2, hri]; exact hm2_eq,
        (hmo5.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hmf)⟩
    | succ rr' =>
      have hlt_bv : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = true := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [show i + 1 < k by omega]
      rcases step_blt_true (regions := regions) (target := 249) (Prog.f_254 s5 hpc5) hpc5 hlt_bv (by decide)
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      have hmo6 : MemEqOutside s s6 (outBase + 8 * i) (outBase + 8 * (i + 1)) := hmo5.trans (memEqOutside_of_mem_eq hm6)
      have hv6 : ∀ r : Fin 4, r.val < k → s6.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r) := by
        intro r hr
        have hs0'eq : s0' = s0 := by have := hlay.1; have := hlay'.1; omega
        have hto : (BitVec.ofNat 64 (srcPtr + 8 * r.val)).toNat = srcPtr + 8 * r.val := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hsrc_eq, hs0'eq]; unfold Prog.SCRATCH_BYTES at hs0_lt hoff_hi; omega)]
        rw [hmo6 _ (by rw [hto]; right; omega)]; exact hv r hr
      rcases ih (i + 1) (by omega) (by omega) hpc6
        (by rw [hreg6, hfr5 .x5 (by decide), hfr4 .x5 (by decide), ht0_3])
        (by rw [hreg6, ht1_5]) (by rw [hreg6, hs1_5])
        (by rw [hreg6, hfr5 .x18 (by decide), hs2_4]) hv6
        with ⟨sf, hrf, hpcf, houtf, hmof⟩
      refine ⟨sf, ((hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6).thenDo hrf).mono (Nat.le_of_eq (by ring)),
        hpcf, fun r hr => by
          by_cases hri : r.val = i
          · have hreq : (⟨r.val, by omega⟩ : Fin 4) = ⟨i, by omega⟩ := Fin.ext hri
            rw [hreq, hri]
            have hto : (BitVec.ofNat 64 (outBase + 8 * i)).toNat = outBase + 8 * i := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
            rw [hmof _ (by rw [hto]; left; omega), getMem_of_mem_eq (hm6.trans hm5_2)]; exact hm2_eq
          · exact houtf r (by omega),
        (hmo6.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩

theorem spec_write_out_halt {regions : MemoryRegions} {s : State} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 248)
    (ht0 : s.getReg .x5 = BitVec.ofNat 64 srcPtr)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hv : ∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf 257 ∧
      s'.getReg .x5 = 1#64 ∧
      s'.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s'.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) := by
  rcases step_addi (regions := regions) (Prog.f_248 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht1_1 : s1.getReg .x6 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
  rcases out_copy_loop hlay hsrc_slot hout_base hout_al hout_sz hdisj hk4 k 0 (by omega) hk1 hpc1
    (by rw [hfr1 .x5 (by decide), ht0]; simp) ht1_1 (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]; simp) (fun r hr => by rw [getMem_of_mem_eq hm1]; exact hv r hr)
    with ⟨s2, hr2, hpc2, hout2, _⟩
  rcases step_addi (regions := regions) (Prog.f_255 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht0_3 : s3.getReg .x5 = 1#64 := by rw [hrd3 (by decide), getReg_x0]; rfl
  rcases step_addi (regions := regions) (Prog.f_256 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  exact ⟨s4, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).mono (by omega), hpc4,
    by rw [hfr4 .x5 (by decide), ht0_3], by rw [hrd4 (by decide), getReg_x0]; rfl,
    fun r => by rw [getMem_of_mem_eq (hm4.trans hm3)]; exact hout2 r (Nat.zero_le _)⟩

/-! ## End-to-End Deterministic Solver Theorem (`W = 715618`, `S = 29248`, `γ = 2299282701/356620609`) -/

def SPACE_BOUND : Nat := 29248
def CYCLE_BOUND : Nat := 715618
def OUT_GAMMA_NUM : Nat := 2299282701
def OUT_GAMMA_DEN : Nat := 356620609

theorem run_exact_4d {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    let res := execute Prog.image CYCLE_BOUND
      (riscvDimensionInitial p Prog.image basis SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN)
      (some (dimensionRegions p k Prog.image SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis
        (riscvDimensionOutput p k OUT_GAMMA_NUM OUT_GAMMA_DEN res.state) ∧
      res.cycles ≤ CYCLE_BOUND := by
  have hk4 : k ≤ 4 := by omega
  have hiw : inputLimbs p = 1 := by interval_cases p <;> decide
  have how : outputLimbs p OUT_GAMMA_NUM OUT_GAMMA_DEN = 1 := by interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p = 17 := by
    have hp1 : 0 < p := by omega
    interval_cases p <;> rfl
  have hbd : ∀ r c : Fin k, |basis r c| < 2 ^ 17 := fun r c => by
    have h := input.2 r c; rw [hbits] at h; rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have hbdet : basis.det ≠ 0 := input.1
  let regs := dimensionRegions p k Prog.image SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN
  let s_init := riscvDimensionInitial p Prog.image basis SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN
  let outBase := riscvDimensionOutputBase p k
  let s0 := regs.scratch.1
  have hbyte : Prog.image.byteSize = 2712 := by rw [Prog.image_byteSize]; rfl
  have hkk : k * k ≤ 16 := by nlinarith
  have hreg_eq : regs =
      { input := (DIMENSION_INPUT_BASE, 8 * (1 + k * k))
        output := (DIMENSION_INPUT_BASE + 8 * (1 + k * k), 8 * k)
        scratch := (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k,
          (SPACE_BOUND - (33 * 64 + 8 * (2712 + 8 * (1 + k * k) + 8 * k))) / 8) } := by
    simp [regs, dimensionRegions, fixedSpaceBits, WORD_BITS, inputBytes, outputBytes,
      riscvDimensionOutputBase, hiw, how, hbyte]
  have hs0_eq : s0 = DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k := by simp [s0, hreg_eq]
  have hout_eq : outBase = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    simp [outBase, riscvDimensionOutputBase, inputBytes, hiw]
  have hlay : ValidScratch regs s0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change Prog.SCRATCH_BYTES ≤ regs.scratch.2; rw [hreg_eq]; dsimp [SPACE_BOUND, Prog.SCRATCH_BYTES]
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · change s0 % 8 = 0; rw [hs0_eq]; unfold DIMENSION_INPUT_BASE; omega
    · change s0 + Prog.SCRATCH_BYTES < 2 ^ 63; rw [hs0_eq]; unfold DIMENSION_INPUT_BASE Prog.SCRATCH_BYTES; omega
  have hin_mem : ∀ r c : Fin k, s_init.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * r.val + c.val))) =
      BitVec.ofInt 64 (basis r c) := by
    intro r c
    have hlimb := dimensionInitial_limb (by omega : p ≤ 1024) hkp Prog.image basis SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN r c 0 (by omega)
    have hidx : (k * r.val + c.val) * inputLimbs p + 0 + 1 = 1 + k * r.val + c.val := by rw [hiw]; omega
    rw [hidx] at hlimb
    simpa [signedLimb] using hlimb
  have hzero_init : ∀ off : Nat, off < Prog.SCRATCH_BYTES →
      s_init.getMem (BitVec.ofNat 64 (s0 + off)) = 0#64 := by
    intro off hoff
    have hto : (BitVec.ofNat 64 (s0 + off)).toNat = s0 + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change s0 + off < 2 ^ 64; rw [hs0_eq]; unfold DIMENSION_INPUT_BASE Prog.SCRATCH_BYTES at *; omega)]
    change (if DIMENSION_INPUT_BASE ≤ (BitVec.ofNat 64 (s0 + off)).toNat ∧
        (BitVec.ofNat 64 (s0 + off)).toNat < riscvDimensionOutputBase p k then _
      else if dataBase Prog.image ≤ (BitVec.ofNat 64 (s0 + off)).toNat then _ else 0) = 0#64
    have hdb : dataBase Prog.image = MEMORY_BYTES := by decide
    rw [hto, hdb, ite_eq_right (by change ¬(DIMENSION_INPUT_BASE ≤ s0 + off ∧ s0 + off < outBase); rw [hs0_eq, hout_eq]; omega),
        ite_eq_right (by change ¬(MEMORY_BYTES ≤ s0 + off); rw [hs0_eq]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES Prog.SCRATCH_BYTES at *; omega)]
    rfl
  have hload_cases := spec_prologue_load (regions := regs) (s := s_init) (k := k)
    (inBase := DIMENSION_INPUT_BASE) (outBase := outBase) (s0 := s0)
    hk hk4 hlay (by simp [hreg_eq]) (by simp [hreg_eq])
    (by unfold DIMENSION_INPUT_BASE; decide) (by change DIMENSION_INPUT_BASE + 8 * (1 + k * k) ≤ s0; rw [hs0_eq]; omega)
    rfl
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg]; rw [show dimensionRegions p k Prog.image SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN = regs from rfl, hreg_eq, hout_eq])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg, s0, regs])
    hin_mem hzero_init
  have hfin : ∃ s_fin v, RunsWithin regs Prog.image s_init s_fin (CYCLE_BOUND - 1) ∧
      s_fin.pc = pcOf 257 ∧ s_fin.getReg .x5 = 1#64 ∧ s_fin.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s_fin.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) ∧
      normSq4 v ≤ 2 ^ 37 ∧
      HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis (extractVec hk4 v) := by
    by_cases hk1 : k = 1
    · rcases hload_cases.1 hk1 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hB_l, _⟩
      rcases step_addi (regions := regs) (Prog.f_247 s_load hpc_l) hpc_l with ⟨s_p, hr_p, hpc_p, hm_p, hrd_p, hfr_p⟩
      have ht0_p : s_p.getReg .x5 = BitVec.ofNat 64 s0 := by rw [hrd_p (by decide), hs0_l, bv64_add_zero]
      rcases spec_write_out_halt (outBase := outBase) (v := embedBasis hk4 basis 0) hlay (bSlot hlay (j := 0) (by decide))
        (by simp [hreg_eq, hout_eq]) (by rw [hout_eq]; unfold DIMENSION_INPUT_BASE; omega) (by simp [hreg_eq]) (by rw [hs0_eq, hout_eq]) hk hk4 hpc_p ht0_p
        (by rw [hfr_p .x9 (by decide), hs1_l]) (by rw [hfr_p .x18 (by decide), hs2_l])
        (fun r _ => by rw [getMem_of_mem_eq hm_p]; simpa using hB_l 0 r)
        with ⟨s_end, hr_end, hpc_end, ht0_end, ha0_end, hout_end⟩
      have hv_norm : normSq4 (embedBasis hk4 basis 0) ≤ 2 ^ 37 := by
        subst hk1
        have h00 := hbd 0 0
        have hsq : (basis 0 0) ^ 2 ≤ (2 ^ 17) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt h00) 2
        unfold normSq4 dot4 embedBasis; simp; nlinarith [hsq]
      have hv_short : HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis (extractVec hk4 (embedBasis hk4 basis 0)) := by
        subst hk1
        exact hermiteShortVector_of_lll_ab le_rfl hk4 1 3 (by decide) (by decide) (by decide) OUT_GAMMA_NUM OUT_GAMMA_DEN (by decide) (by decide) (by unfold OUT_GAMMA_NUM OUT_GAMMA_DEN; norm_num) basis hbdet (embedBasis hk4 basis) (embed_rowPadded hk4 basis) (by rw [extract_embed]) ⟨![1], fun r => by fin_cases r; simp [extractVec, embedBasis]⟩ ⟨fun i l hli hi1 => by omega, fun i hi1 hi1' => by omega⟩
        
      exact ⟨s_end, embedBasis hk4 basis 0, ((hr_load.thenDo hr_p).thenDo hr_end).mono (by decide),
        hpc_end, ht0_end, ha0_end, hout_end, hv_norm, hv_short⟩
    · have hk2 : 2 ≤ k := by omega
      rcases hload_cases.2 hk2 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hs3_l, hB_l, _⟩
      rcases spec_lll_full hlay hk2 hk4 hbdet hbd hpc_l hs0_l hs1_l hs2_l hs3_l hB_l
        with ⟨s_lll, B_lll, hr_lll, hpc_lll, hs0_lll, hs1_lll, hs2_lll, hB_lll, hlat_lll, hpad_lll, hzero_lll, hdet_lll, hlll_lll, hnorm_lll, _⟩
      rcases step_addi (regions := regs) (Prog.f_247 s_lll hpc_lll) hpc_lll with ⟨s_p, hr_p, hpc_p, hm_p, hrd_p, hfr_p⟩
      have ht0_p : s_p.getReg .x5 = BitVec.ofNat 64 s0 := by rw [hrd_p (by decide), hs0_lll, bv64_add_zero]
      rcases spec_write_out_halt (outBase := outBase) (v := B_lll 0) hlay (bSlot hlay (j := 0) (by decide))
        (by simp [hreg_eq, hout_eq]) (by rw [hout_eq]; unfold DIMENSION_INPUT_BASE; omega) (by simp [hreg_eq]) (by rw [hs0_eq, hout_eq]) hk hk4
        hpc_p ht0_p (by rw [hfr_p .x9 (by decide), hs1_lll]) (by rw [hfr_p .x18 (by decide), hs2_lll])
        (fun r _ => by rw [getMem_of_mem_eq hm_p]; simpa using hB_lll 0 r)
        with ⟨s_end, hr_end, hpc_end, ht0_end, ha0_end, hout_end⟩
      have hshort_lll : HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis (extractVec hk4 (B_lll 0)) :=
        hermiteShortVector_of_lll_ab hk hk4 1 3 (by decide) (by decide) (by decide) OUT_GAMMA_NUM OUT_GAMMA_DEN (by decide) (by decide) (by unfold OUT_GAMMA_NUM OUT_GAMMA_DEN; norm_num) basis hbdet B_lll hpad_lll hdet_lll (hlat_lll ⟨0, hk⟩) hlll_lll
      exact ⟨s_end, B_lll 0, (((hr_load.thenDo hr_lll).thenDo hr_p).thenDo hr_end).mono (by decide),
        hpc_end, ht0_end, ha0_end, hout_end, hnorm_lll 0 hk, hshort_lll⟩
  rcases hfin with ⟨s_fin, v, hr_fin, hpc_fin, ht0_fin, ha0_fin, hout_fin, hv_norm, hv_short⟩
  have hhalt := hr_fin.halt_at_ecall (W := CYCLE_BOUND) (by decide) hpc_fin ht0_fin ha0_fin
  rcases hhalt with ⟨hex, hst, hcyc⟩
  refine ⟨hex, ?_, hcyc⟩
  have hout_eq_vec : riscvDimensionOutput p k OUT_GAMMA_NUM OUT_GAMMA_DEN
      (execute Prog.image CYCLE_BOUND s_init (some regs)).state = extractVec hk4 v := by
    rw [hst]; funext i
    simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero]
    change (s_fin.getMem (BitVec.ofNat 64 (outBase + 8 * i.val))).toInt = v ⟨i.val, by omega⟩
    rw [hout_fin i]
    have hvi_sq : (v ⟨i.val, by omega⟩) ^ 2 ≤ 2 ^ 37 := by
      have hle : (v ⟨i.val, by omega⟩) ^ 2 ≤ normSq4 v := by
        unfold normSq4 dot4
        have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
        rcases hi4 with h|h|h|h <;> simp [h] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      exact le_trans hle hv_norm
    have hvi_abs : |v ⟨i.val, by omega⟩| ≤ 2 ^ 19 :=
      abs_le_of_sq_le (by decide) (le_trans hvi_sq (by decide))
    rw [abs_le] at hvi_abs
    exact bitvec64_ofInt_toInt_eq (by omega) (by omega)
  rw [hout_eq_vec]
  exact hv_short

end HermiteSVP.Dim4
