import Submission.Input
import Submission.FirstColumn

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter RiscvChallenge

/-- 24-instruction unrolled first-column copy with zero-overhead `k = 4` dispatch via `a6`.
For `S = 4224`, `a6 = scratch_bytes` is `0` iff `k = 4` (and `64, 112, 144` for `k = 3, 2, 1`).
For `k = 3`, `addi t0, a2, -2` simultaneously computes the branch key and the HALT selector `t0 = 1`.
Worst-case execution is 12 cycles (`k = 4: 12`, `k = 3: 12`, `k = 2: 12`, `k = 1: 8`). -/
def image : Image := ⟨[
  0x00853383, --  0 (0x1000): ld   x7, 8(a0)
  0x0075b023, --  1 (0x1004): sd   x7, 0(a1)
  0x02081463, --  2 (0x1008): bne  a6, zero, +40  -> 12 (0x1030)
  0x02853383, --  3 (0x100c): ld   x7, 40(a0)
  0x0075b423, --  4 (0x1010): sd   x7, 8(a1)
  0x04853383, --  5 (0x1014): ld   x7, 72(a0)
  0x0075b823, --  6 (0x1018): sd   x7, 16(a1)
  0x06853383, --  7 (0x101c): ld   x7, 104(a0)
  0x0075bc23, --  8 (0x1020): sd   x7, 24(a1)
  0x00100293, --  9 (0x1024): addi t0, zero, 1
  0x00000513, -- 10 (0x1028): addi a0, zero, 0
  0x00000073, -- 11 (0x102c): ecall
  0xffe60293, -- 12 (0x1030): addi t0, a2, -2
  0xfe02c8e3, -- 13 (0x1034): blt  t0, zero, -16  ->  9 (0x1024)
  0x00028e63, -- 14 (0x1038): beq  t0, zero, +28  -> 21 (0x1054)
  0x02053383, -- 15 (0x103c): ld   x7, 32(a0)
  0x0075b423, -- 16 (0x1040): sd   x7, 8(a1)
  0x03853383, -- 17 (0x1044): ld   x7, 56(a0)
  0x0075b823, -- 18 (0x1048): sd   x7, 16(a1)
  0x00000513, -- 19 (0x104c): addi a0, zero, 0
  0x00000073, -- 20 (0x1050): ecall
  0x01853383, -- 21 (0x1054): ld   x7, 24(a0)
  0x0075b423, -- 22 (0x1058): sd   x7, 8(a1)
  0xfc9ff06f  -- 23 (0x105c): jal  zero, -56      ->  9 (0x1024)
], []⟩

private abbrev word := BitVec.ofNat 64
private def source (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * row

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem step_pure {regions : MemoryRegions} {s : State} (idx : Nat) (ins : Instr)
    (hidx : idx < 2^40) (hpc : s.pc = word (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base ins))
    (hmem : instructionMemoryAllowed (some regions) image s (.base ins) = true)
    (hord : ordinaryStep s (.base ins) = some (execInstrBr s ins))
    (hcyc : instructionCycles (.base ins) = 1) :
    GuardedRuns regions image s (execInstrBr s ins) 1 1 := by
  simpa [hcyc] using GuardedRuns.ordinary (fetch_of_code image s idx (.base ins) hidx hpc hdec) hmem hord

/-- Abstract specification for one `ld x7, offSrc(a0); sd x7, offDst(a1)` pair.
Returns an opaque successor state `s'` so chained states never expand syntactically. -/
private theorem copy_pair_spec {regions : MemoryRegions} {s : State}
    (idx : Nat) (offSrc offDst : BitVec 12) (aSrc aDst : Nat)
    (hidx1 : idx < 2^40) (hidx2 : idx + 1 < 2^40)
    (hpc : s.pc = word (4096 + 4 * idx))
    (hdec1 : (image.code[idx]?).bind decodeInstruction = some (.base (.LD .x7 .x10 offSrc)))
    (hdec2 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x7 offDst)))
    (hsrc : s.getReg .x10 + signExtend12 offSrc = word aSrc)
    (hdst : s.getReg .x11 + signExtend12 offDst = word aDst)
    (hperm1 : regions.permits image (word aSrc).toNat 8 false = true)
    (hvalid1 : accessValid (word aSrc) 8 = true)
    (hperm2 : regions.permits image (word aDst).toNat 8 true = true)
    (hvalid2 : accessValid (word aDst) 8 = true) :
    ∃ s', GuardedRuns regions image s s' 2 2 ∧
      s'.pc = word (4096 + 4 * (idx + 2)) ∧
      (∀ r : Reg, r ≠ .x7 → s'.getReg r = s.getReg r) ∧
      (∀ addr : Word, s'.getMem addr = if addr = word aDst then s.getMem (word aSrc) else s.getMem addr) := by
  let s1 := execInstrBr s (.LD .x7 .x10 offSrc)
  let s2 := execInstrBr s1 (.SD .x11 .x7 offDst)
  have h1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD .x7 .x10 offSrc)) hidx1 hpc hdec1)
    · change regions.permits image (s.getReg .x10 + signExtend12 offSrc).toNat 8 false = true
      rw [hsrc]; exact hperm1
    · change (if accessValid (s.getReg .x10 + signExtend12 offSrc) 8 then some _ else none) = _
      rw [hsrc, hvalid1]; rfl
  have hpc1 : s1.pc = word (4096 + 4 * (idx + 1)) := by
    change s.pc + 4 = _; rw [hpc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]
    exact congrArg word (by omega)
  have hdst1 : s1.getReg .x11 + signExtend12 offDst = word aDst := by
    change s.getReg .x11 + signExtend12 offDst = _; exact hdst
  have h2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 (idx + 1) (.base (.SD .x11 .x7 offDst)) hidx2 hpc1 hdec2)
    · change regions.permits image (s1.getReg .x11 + signExtend12 offDst).toNat 8 true = true
      rw [hdst1]; exact hperm2
    · change (if accessValid (s1.getReg .x11 + signExtend12 offDst) 8 then some _ else none) = _
      rw [hdst1, hvalid2]; rfl
  refine ⟨s2, h1.thenDo h2, ?_, ?_, ?_⟩
  · change s1.pc + 4 = _; rw [hpc1]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]
    exact congrArg word (by omega)
  · intro r hr
    change (s.setReg .x7 _).getReg r = s.getReg r
    simp [MachineState.getReg, MachineState.setReg, hr]
  · intro addr
    change (s.setMem (s.getReg .x11 + signExtend12 offDst) (s.getMem (s.getReg .x10 + signExtend12 offSrc))).getMem addr = _
    rw [readMem_writeMem, hdst, hsrc]

/-- Abstract specification for a branch or `jal x0` that preserves memory and all registers. -/
private theorem jump_spec {regions : MemoryRegions} {s : State} (idx : Nat) (ins : Instr) (target : Word)
    (hidx : idx < 2^40) (hpc : s.pc = word (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base ins))
    (hmem : instructionMemoryAllowed (some regions) image s (.base ins) = true)
    (hord : ordinaryStep s (.base ins) = some (execInstrBr s ins))
    (hcyc : instructionCycles (.base ins) = 1)
    (htarget : (execInstrBr s ins).pc = target)
    (hregs : ∀ r : Reg, (execInstrBr s ins).getReg r = s.getReg r)
    (hmemeq : ∀ addr : Word, (execInstrBr s ins).getMem addr = s.getMem addr) :
    ∃ s', GuardedRuns regions image s s' 1 1 ∧ s'.pc = target ∧
      (∀ r : Reg, s'.getReg r = s.getReg r) ∧ (∀ addr : Word, s'.getMem addr = s.getMem addr) :=
  ⟨execInstrBr s ins, step_pure idx ins hidx hpc hdec hmem hord hcyc, htarget, hregs, hmemeq⟩

/-- Abstract specification for `addi t0, a2, -2` at index 12 (`0x1030`). -/
private theorem addi_t0_spec {regions : MemoryRegions} {s : State} (v : Word)
    (hpc : s.pc = word 0x1030) (ha2 : s.getReg .x12 = v) :
    ∃ s', GuardedRuns regions image s s' 1 1 ∧ s'.pc = word 0x1034 ∧
      s'.getReg .x5 = v + signExtend12 (-2) ∧
      (∀ r : Reg, r ≠ .x5 → s'.getReg r = s.getReg r) ∧
      (∀ addr : Word, s'.getMem addr = s.getMem addr) := by
  refine ⟨execInstrBr s (.ADDI .x5 .x12 (-2)),
    step_pure 12 (.ADDI .x5 .x12 (-2)) (by decide) hpc rfl rfl rfl rfl, ?_, ?_, ?_, fun _ => rfl⟩
  · change s.pc + 4 = _; rw [hpc]; rfl
  · change s.getReg .x12 + signExtend12 (-2) = _; rw [ha2]
  · intro r hr; simp [execInstrBr, MachineState.setPC, MachineState.getReg, MachineState.setReg, hr]

/-- Halt sequence from index 9 (`addi t0, zero, 1; addi a0, zero, 0; ecall`) preserves memory. -/
private theorem halt_from_9_spec {regions : MemoryRegions} {s0 s : State} (hpc : s.pc = word 0x1024)
    (steps cycles extra : Nat)
    (hrun : GuardedRuns regions image s0 s steps cycles) :
    let res := execute image (steps + 3 + extra) s0 (some regions)
    res.exit = .success ∧ res.cycles = cycles + 3 ∧
      (∀ addr : Word, res.state.getMem addr = s.getMem addr) := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have h9 := step_pure (regions := regions) (s := s) 9 (.ADDI .x5 .x0 1) (by decide) hpc rfl rfl rfl rfl
  have hpc1 : s1.pc = word 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  have h10 := step_pure (regions := regions) (s := s1) 10 (.ADDI .x10 .x0 0) (by decide) hpc1 rfl rfl rfl rfl
  have hpc2 : s2.pc = word 0x102c := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hcomb := hrun.thenDo h9 |>.thenDo h10
  have hhalt := hcomb.halt_success (fetch_of_code image s2 11 (.base .ECALL) (by decide) hpc2 rfl) rfl rfl extra
  dsimp only
  rw [show steps + 3 + extra = steps + 1 + 1 + (extra + 1) by omega, hhalt]
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-- Halt sequence from index 19 (`addi a0, zero, 0; ecall`) when `t0 = 1` already holds. -/
private theorem halt_from_19_spec {regions : MemoryRegions} {s0 s : State}
    (hpc : s.pc = word 0x104c) (ht0 : s.getReg .x5 = 1#64)
    (steps cycles extra : Nat)
    (hrun : GuardedRuns regions image s0 s steps cycles) :
    let res := execute image (steps + 2 + extra) s0 (some regions)
    res.exit = .success ∧ res.cycles = cycles + 2 ∧
      (∀ addr : Word, res.state.getMem addr = s.getMem addr) := by
  let s1 := execInstrBr s (.ADDI .x10 .x0 0)
  have h19 := step_pure (regions := regions) (s := s) 19 (.ADDI .x10 .x0 0) (by decide) hpc rfl rfl rfl rfl
  have hpc1 : s1.pc = word 0x1050 := by change s.pc + 4 = _; rw [hpc]; rfl
  have ht0' : s1.getReg .x5 = 1#64 := by change s.getReg .x5 = _; exact ht0
  have hcomb := hrun.thenDo h19
  have hhalt := hcomb.halt_success (fetch_of_code image s1 20 (.base .ECALL) (by decide) hpc1 rfl) ht0' rfl extra
  dsimp only
  rw [show steps + 2 + extra = steps + 1 + (extra + 1) by omega, hhalt]
  exact ⟨rfl, rfl, fun _ => rfl⟩

private theorem execute_12 {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4) :
    let S := 4224
    let a := sharpGammaNum
    let b := sharpGammaDen
    let result := execute image 12 (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    result.exit = .success ∧
      (∀ i : Fin k, result.state.getMem (word (destination k i.val)) =
        BitVec.ofInt 64 (basis i ⟨0, hk⟩)) ∧
      result.cycles ≤ 12 := by
  intro S a b
  have hiw : inputLimbs p = 1 := by interval_cases p <;> decide
  have how : outputLimbs p a b = 1 := by interval_cases p <;> decide
  have hreg_eq : dimensionRegions p k image S a b =
      { input := (DIMENSION_INPUT_BASE, 8 * (1 + k * k))
        output := (DIMENSION_INPUT_BASE + 8 * (1 + k * k), 8 * k)
        scratch := (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k,
          (4224 - (33 * 64 + 8 * (96 + 8 * (1 + k * k) + 8 * k))) / 8) } := by
    simp [dimensionRegions, fixedSpaceBits, WORD_BITS, inputBytes, outputBytes,
      riscvDimensionOutputBase, hiw, how, S, Image.byteSize, image]
  have hin_all (i : Fin k) : (riscvDimensionInitial p image basis S a b).getMem (word (source k i.val)) =
      BitVec.ofInt 64 (basis i ⟨0, hk⟩) :=
    Starter.initial_firstColumn image basis hkp hp S a b i
  have hk_le : k ≤ 4 := by omega
  clear hkp hp
  interval_cases k
  · -- k = 1: 8 cycles
    let s0 := riscvDimensionInitial p image basis S a b
    let regs := dimensionRegions p 1 image S a b
    have hpc0 : s0.pc = word 0x1000 := rfl
    have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have ha1 : s0.getReg .x11 = word (destination 1 0) := by
      simp [s0, riscvDimensionInitial, hreg_eq, destination]; rfl
    have ha2 : s0.getReg .x12 = word 1 := rfl
    have ha6 : s0.getReg .x16 = word 144 := by simp [s0, riscvDimensionInitial, hreg_eq]; rfl
    obtain ⟨s2, h02, hpc2, hreg2, hmem2⟩ := copy_pair_spec (regions := regs) (s := s0) 0 8 0
      (source 1 0) (destination 1 0) (by decide) (by decide) hpc0 rfl rfl
      (by rw [ha0]; decide) (by rw [ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s3, h23, hpc3, hreg3, hmem3⟩ := jump_spec (regions := regs) (s := s2) 2 (.BNE .x16 .x0 40)
      (word 0x1030) (by decide) hpc2 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, hreg2 .x16 (by decide), ha6, hpc2, show s2.getReg .x0 = 0 from rfl, signExtend13, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s4, h34, hpc4, ht0_4, hreg4, hmem4⟩ := addi_t0_spec (regions := regs) (s := s3) (word 1) hpc3
      (by rw [hreg3, hreg2 .x12 (by decide), ha2])
    obtain ⟨s5, h45, hpc5, _, hmem5⟩ := jump_spec (regions := regs) (s := s4) 13 (.BLT .x5 .x0 (-16))
      (word 0x1024) (by decide) hpc4 rfl rfl rfl rfl
      (by
        have hneg : s4.getReg .x5 = BitVec.ofInt 64 (-1) := by rw [ht0_4]; decide
        simp [execInstrBr, MachineState.setPC, hneg, hpc4, show s4.getReg .x0 = 0 from rfl, signExtend13, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    have h05 := h02.thenDo h23 |>.thenDo h34 |>.thenDo h45
    obtain ⟨hex, hcyc, hmend⟩ := halt_from_9_spec hpc5 5 5 4 h05
    refine ⟨hex, fun i => ?_, ?_⟩
    · fin_cases i; dsimp only
      rw [hmend, hmem5, hmem4, hmem3, hmem2, if_pos rfl, hin_all ⟨0, by decide⟩]
    · change (execute image (5 + 3 + 4) s0 (some regs)).cycles ≤ 12; rw [hcyc]; decide

  · -- k = 2: 12 cycles
    let s0 := riscvDimensionInitial p image basis S a b
    let regs := dimensionRegions p 2 image S a b
    have hpc0 : s0.pc = word 0x1000 := rfl
    have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have ha1 : s0.getReg .x11 = word (destination 2 0) := by
      simp [s0, riscvDimensionInitial, hreg_eq, destination]; rfl
    have ha2 : s0.getReg .x12 = word 2 := rfl
    have ha6 : s0.getReg .x16 = word 112 := by simp [s0, riscvDimensionInitial, hreg_eq]; rfl
    obtain ⟨s2, h02, hpc2, hreg2, hmem2⟩ := copy_pair_spec (regions := regs) (s := s0) 0 8 0
      (source 2 0) (destination 2 0) (by decide) (by decide) hpc0 rfl rfl
      (by rw [ha0]; decide) (by rw [ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s3, h23, hpc3, hreg3, hmem3⟩ := jump_spec (regions := regs) (s := s2) 2 (.BNE .x16 .x0 40)
      (word 0x1030) (by decide) hpc2 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, hreg2 .x16 (by decide), ha6, hpc2, show s2.getReg .x0 = 0 from rfl, signExtend13, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s4, h34, hpc4, ht0_4, hreg4, hmem4⟩ := addi_t0_spec (regions := regs) (s := s3) (word 2) hpc3
      (by rw [hreg3, hreg2 .x12 (by decide), ha2])
    have ht0_zero : s4.getReg .x5 = 0#64 := by rw [ht0_4]; decide
    obtain ⟨s5, h45, hpc5, hreg5, hmem5⟩ := jump_spec (regions := regs) (s := s4) 13 (.BLT .x5 .x0 (-16))
      (word 0x1038) (by decide) hpc4 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, ht0_zero, hpc4, show s4.getReg .x0 = 0 from rfl, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s6, h56, hpc6, hreg6, hmem6⟩ := jump_spec (regions := regs) (s := s5) 14 (.BEQ .x5 .x0 28)
      (word 0x1054) (by decide) hpc5 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, hreg5 .x5, ht0_zero, hpc5, show s5.getReg .x0 = 0 from rfl, signExtend13, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s8, h68, hpc8, _, hmem8⟩ := copy_pair_spec (regions := regs) (s := s6) 21 24 8
      (source 2 1) (destination 2 1) (by decide) (by decide) hpc6 rfl rfl
      (by rw [hreg6, hreg5, hreg4 .x10 (by decide), hreg3, hreg2 .x10 (by decide), ha0]; decide)
      (by rw [hreg6, hreg5, hreg4 .x11 (by decide), hreg3, hreg2 .x11 (by decide), ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    let s9 := execInstrBr s8 (.JAL .x0 (-56))
    have h89 : GuardedRuns regs image s8 s9 1 1 := step_pure 23 (.JAL .x0 (-56)) (by decide) hpc8 rfl rfl rfl rfl
    have hpc9 : s9.pc = word 0x1024 := by
      simp [s9, execInstrBr, MachineState.setPC, MachineState.setReg, hpc8, signExtend21, word]
    have hmem9 (addr : Word) : s9.getMem addr = s8.getMem addr := by
      simp [s9, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getMem]
    have h09 := h02.thenDo h23 |>.thenDo h34 |>.thenDo h45 |>.thenDo h56 |>.thenDo h68 |>.thenDo h89
    obtain ⟨hex, hcyc, hmend⟩ := halt_from_9_spec hpc9 9 9 0 h09
    refine ⟨hex, fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only
      · rw [hmend, hmem9, hmem8, if_neg (by decide : word (destination 2 0) ≠ word (destination 2 1)),
          hmem6, hmem5, hmem4, hmem3, hmem2, if_pos rfl, hin_all ⟨0, by decide⟩]
      · rw [hmend, hmem9, hmem8, if_pos rfl, hmem6, hmem5, hmem4, hmem3, hmem2,
          if_neg (by decide : word (source 2 1) ≠ word (destination 2 0)), hin_all ⟨1, by decide⟩]
    · change (execute image (9 + 3 + 0) s0 (some regs)).cycles ≤ 12; rw [hcyc]

  · -- k = 3: 12 cycles (t0 = 1 already set by addi t0, a2, -2!)
    let s0 := riscvDimensionInitial p image basis S a b
    let regs := dimensionRegions p 3 image S a b
    have hpc0 : s0.pc = word 0x1000 := rfl
    have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have ha1 : s0.getReg .x11 = word (destination 3 0) := by
      simp [s0, riscvDimensionInitial, hreg_eq, destination]; rfl
    have ha2 : s0.getReg .x12 = word 3 := rfl
    have ha6 : s0.getReg .x16 = word 64 := by simp [s0, riscvDimensionInitial, hreg_eq]; rfl
    obtain ⟨s2, h02, hpc2, hreg2, hmem2⟩ := copy_pair_spec (regions := regs) (s := s0) 0 8 0
      (source 3 0) (destination 3 0) (by decide) (by decide) hpc0 rfl rfl
      (by rw [ha0]; decide) (by rw [ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s3, h23, hpc3, hreg3, hmem3⟩ := jump_spec (regions := regs) (s := s2) 2 (.BNE .x16 .x0 40)
      (word 0x1030) (by decide) hpc2 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, hreg2 .x16 (by decide), ha6, hpc2, show s2.getReg .x0 = 0 from rfl, signExtend13, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s4, h34, hpc4, ht0_4, hreg4, hmem4⟩ := addi_t0_spec (regions := regs) (s := s3) (word 3) hpc3
      (by rw [hreg3, hreg2 .x12 (by decide), ha2])
    have ht0_one : s4.getReg .x5 = 1#64 := by rw [ht0_4]; decide
    obtain ⟨s5, h45, hpc5, hreg5, hmem5⟩ := jump_spec (regions := regs) (s := s4) 13 (.BLT .x5 .x0 (-16))
      (word 0x1038) (by decide) hpc4 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, ht0_one, hpc4, show s4.getReg .x0 = 0 from rfl, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s6, h56, hpc6, hreg6, hmem6⟩ := jump_spec (regions := regs) (s := s5) 14 (.BEQ .x5 .x0 28)
      (word 0x103c) (by decide) hpc5 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, hreg5 .x5, ht0_one, hpc5, show s5.getReg .x0 = 0 from rfl, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s8, h68, hpc8, hreg8, hmem8⟩ := copy_pair_spec (regions := regs) (s := s6) 15 32 8
      (source 3 1) (destination 3 1) (by decide) (by decide) hpc6 rfl rfl
      (by rw [hreg6, hreg5, hreg4 .x10 (by decide), hreg3, hreg2 .x10 (by decide), ha0]; decide)
      (by rw [hreg6, hreg5, hreg4 .x11 (by decide), hreg3, hreg2 .x11 (by decide), ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s10, h810, hpc10, hreg10, hmem10⟩ := copy_pair_spec (regions := regs) (s := s8) 17 56 16
      (source 3 2) (destination 3 2) (by decide) (by decide) hpc8 rfl rfl
      (by rw [hreg8 .x10 (by decide), hreg6, hreg5, hreg4 .x10 (by decide), hreg3, hreg2 .x10 (by decide), ha0]; decide)
      (by rw [hreg8 .x11 (by decide), hreg6, hreg5, hreg4 .x11 (by decide), hreg3, hreg2 .x11 (by decide), ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    have ht0_10 : s10.getReg .x5 = 1#64 := by
      rw [hreg10 .x5 (by decide), hreg8 .x5 (by decide), hreg6, hreg5, ht0_one]
    have h010 := h02.thenDo h23 |>.thenDo h34 |>.thenDo h45 |>.thenDo h56 |>.thenDo h68 |>.thenDo h810
    obtain ⟨hex, hcyc, hmend⟩ := halt_from_19_spec hpc10 ht0_10 10 10 0 h010
    refine ⟨hex, fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only
      · rw [hmend, hmem10, if_neg (by decide : word (destination 3 0) ≠ word (destination 3 2)),
          hmem8, if_neg (by decide : word (destination 3 0) ≠ word (destination 3 1)),
          hmem6, hmem5, hmem4, hmem3, hmem2, if_pos rfl, hin_all ⟨0, by decide⟩]
      · rw [hmend, hmem10, if_neg (by decide : word (destination 3 1) ≠ word (destination 3 2)),
          hmem8, if_pos rfl, hmem6, hmem5, hmem4, hmem3, hmem2,
          if_neg (by decide : word (source 3 1) ≠ word (destination 3 0)), hin_all ⟨1, by decide⟩]
      · rw [hmend, hmem10, if_pos rfl, hmem8, if_neg (by decide : word (source 3 2) ≠ word (destination 3 1)),
          hmem6, hmem5, hmem4, hmem3, hmem2,
          if_neg (by decide : word (source 3 2) ≠ word (destination 3 0)), hin_all ⟨2, by decide⟩]
    · change (execute image (10 + 2 + 0) s0 (some regs)).cycles ≤ 12; rw [hcyc]

  · -- k = 4: 12 cycles (zero-overhead fallthrough when a6 == 0!)
    let s0 := riscvDimensionInitial p image basis S a b
    let regs := dimensionRegions p 4 image S a b
    have hpc0 : s0.pc = word 0x1000 := rfl
    have ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have ha1 : s0.getReg .x11 = word (destination 4 0) := by
      simp [s0, riscvDimensionInitial, hreg_eq, destination]; rfl
    have ha6 : s0.getReg .x16 = 0#64 := by simp [s0, riscvDimensionInitial, hreg_eq]; rfl
    obtain ⟨s2, h02, hpc2, hreg2, hmem2⟩ := copy_pair_spec (regions := regs) (s := s0) 0 8 0
      (source 4 0) (destination 4 0) (by decide) (by decide) hpc0 rfl rfl
      (by rw [ha0]; decide) (by rw [ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s3, h23, hpc3, hreg3, hmem3⟩ := jump_spec (regions := regs) (s := s2) 2 (.BNE .x16 .x0 40)
      (word 0x100c) (by decide) hpc2 rfl rfl rfl rfl
      (by simp [execInstrBr, MachineState.setPC, hreg2 .x16 (by decide), ha6, hpc2, show s2.getReg .x0 = 0 from rfl, word])
      (fun r => by dsimp [execInstrBr]; split <;> simp) (fun _ => by dsimp [execInstrBr]; split <;> simp)
    obtain ⟨s5, h35, hpc5, hreg5, hmem5⟩ := copy_pair_spec (regions := regs) (s := s3) 3 40 8
      (source 4 1) (destination 4 1) (by decide) (by decide) hpc3 rfl rfl
      (by rw [hreg3, hreg2 .x10 (by decide), ha0]; decide)
      (by rw [hreg3, hreg2 .x11 (by decide), ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s7, h57, hpc7, hreg7, hmem7⟩ := copy_pair_spec (regions := regs) (s := s5) 5 72 16
      (source 4 2) (destination 4 2) (by decide) (by decide) hpc5 rfl rfl
      (by rw [hreg5 .x10 (by decide), hreg3, hreg2 .x10 (by decide), ha0]; decide)
      (by rw [hreg5 .x11 (by decide), hreg3, hreg2 .x11 (by decide), ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    obtain ⟨s9, h79, hpc9, _, hmem9⟩ := copy_pair_spec (regions := regs) (s := s7) 7 104 24
      (source 4 3) (destination 4 3) (by decide) (by decide) hpc7 rfl rfl
      (by rw [hreg7 .x10 (by decide), hreg5 .x10 (by decide), hreg3, hreg2 .x10 (by decide), ha0]; decide)
      (by rw [hreg7 .x11 (by decide), hreg5 .x11 (by decide), hreg3, hreg2 .x11 (by decide), ha1]; decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
      (by rw [show regs = _ from hreg_eq]; decide) (by decide)
    have h09 := h02.thenDo h23 |>.thenDo h35 |>.thenDo h57 |>.thenDo h79
    obtain ⟨hex, hcyc, hmend⟩ := halt_from_9_spec hpc9 9 9 0 h09
    refine ⟨hex, fun i => ?_, ?_⟩
    · fin_cases i <;> dsimp only
      · rw [hmend, hmem9, if_neg (by decide : word (destination 4 0) ≠ word (destination 4 3)),
          hmem7, if_neg (by decide : word (destination 4 0) ≠ word (destination 4 2)),
          hmem5, if_neg (by decide : word (destination 4 0) ≠ word (destination 4 1)),
          hmem3, hmem2, if_pos rfl, hin_all ⟨0, by decide⟩]
      · rw [hmend, hmem9, if_neg (by decide : word (destination 4 1) ≠ word (destination 4 3)),
          hmem7, if_neg (by decide : word (destination 4 1) ≠ word (destination 4 2)),
          hmem5, if_pos rfl, hmem3, hmem2,
          if_neg (by decide : word (source 4 1) ≠ word (destination 4 0)), hin_all ⟨1, by decide⟩]
      · rw [hmend, hmem9, if_neg (by decide : word (destination 4 2) ≠ word (destination 4 3)),
          hmem7, if_pos rfl, hmem5, if_neg (by decide : word (source 4 2) ≠ word (destination 4 1)),
          hmem3, hmem2, if_neg (by decide : word (source 4 2) ≠ word (destination 4 0)), hin_all ⟨2, by decide⟩]
      · rw [hmend, hmem9, if_pos rfl, hmem7, if_neg (by decide : word (source 4 3) ≠ word (destination 4 2)),
          hmem5, if_neg (by decide : word (source 4 3) ≠ word (destination 4 1)),
          hmem3, hmem2, if_neg (by decide : word (source 4 3) ≠ word (destination 4 0)), hin_all ⟨3, by decide⟩]
    · change (execute image (9 + 3 + 0) s0 (some regs)).cycles ≤ 12; rw [hcyc]

/-- End-to-end deterministic execution theorem at `W = 12`, `S = 4224`, `gamma = 91623434939 / 349519`. -/
theorem run {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 12 (riscvDimensionInitial p image basis 4224 sharpGammaNum sharpGammaDen)
      (some (dimensionRegions p k image 4224 sharpGammaNum sharpGammaDen))
    result.exit = .success ∧
      riscvDimensionOutput p k sharpGammaNum sharpGammaDen result.state =
        (fun i : Fin k => basis i ⟨0, hk⟩) ∧
      result.cycles ≤ 12 := by
  have hiw : inputLimbs p = 1 := by interval_cases p <;> decide
  have how : outputLimbs p sharpGammaNum sharpGammaDen = 1 := by interval_cases p <;> decide
  have hbase : riscvDimensionOutputBase p k = destination k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, hiw, destination]
  obtain ⟨halted, hmem, hcyc⟩ := execute_12 basis hk hkp hp
  refine ⟨halted, ?_, hcyc⟩
  funext i
  simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
  refine (congrArg BitVec.toInt (hmem i)).trans ?_
  have entry := input.2 i ⟨0, hk⟩
  have bits : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [bits] at entry
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
