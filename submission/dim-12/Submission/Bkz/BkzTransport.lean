import Submission.CellOuter64Output
import Submission.CellAbi64Layout

/-!
# Generic `Riscv.execute` Transport for Patched/Extended BKZ Images

Zero edits to the 477 base `ref-dim-128` files. This module proves:
1. `region_monotone_frame`: any `ControlLoop64.Cps` trace under `baseRegs`
   lifts to any superset `extRegs`, while preserving every aligned doubleword
   strictly outside `baseRegs` (in particular `bkzPersist[0..3]` and all
   `.bkz*` cells at offset `≥ CellLayout64.scratchBytes`).
2. `OutputTrap`: an invariant closed under non-halting `CellImage64.image` steps
   covering `[2990..3019] ∪ [3508..3523]` plus `Digit32OutputWord` `[3040..3051]`
   with return link `x1 = pcAt 3015`.
3. `transport_core`: lifts any `Cps CellImage64.image (some baseRegs) s t steps cycles`
   with `¬ OutputTrap t` (e.g. `t.pc = pcAt 2989`, `pcAt 988`, or `pcAt 337`)
   to `bkzImg` (agreeing with `CellImage64.image` on `[0..2988] ∪ [2990..3523]`)
   and `some extRegs`, together with external-memory framing.
4. `transport_output`: lifts `CellOuter64.output_wide_at` from `pcAt 2989` on
   `CellImage64.image` to `pcAt 2990` (with `x21 = 0`) on `bkzImg` and `some extRegs`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

namespace HermiteSVP.Bkz.Transport

open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll ControlLoop64 CellLayout64

/-! ## Alignment Bitmask Lemma (Zero Extra Axioms) -/

private theorem and_mask7_eq (x : Word) :
    x &&& ~~~7#64 = BitVec.ofNat 64 (8 * (x.toNat / 8)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and]
  have hshift : 8 * (x.toNat / 8) = (x.toNat >>> 3) <<< 3 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hshift, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h3 : i < 3
  · have hdec : decide (3 ≤ i) = false := decide_eq_false (by omega)
    have h7 : Nat.testBit 7 i = true := by
      interval_cases i <;> rfl
    simp [hdec, h7]
  · have hdec : decide (3 ≤ i) = true := decide_eq_true (by omega)
    have h7 : Nat.testBit 7 i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hidx : 3 + (i - 3) = i := by omega
    rw [hdec, h7, hidx]
    simp only [Bool.not_false, Bool.and_true, Bool.true_and]
    rfl

private theorem toNat_and_mask7_le (x : Word) : (x &&& ~~~7#64).toNat ≤ x.toNat := by
  rw [and_mask7_eq, BitVec.toNat_ofNat]
  have hlt : 8 * (x.toNat / 8) < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_div_le _ _) x.isLt
  rw [Nat.mod_eq_of_lt hlt]
  exact Nat.mul_div_le _ _

private theorem alignToDword_of_aligned8 (addr : Word) (h : addr.toNat % 8 = 0) :
    alignToDword addr = addr := by
  unfold alignToDword
  rw [and_mask7_eq]
  have heq : 8 * (addr.toNat / 8) = addr.toNat := by omega
  rw [heq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Image Agreement and Region Monotonicity -/

/-- `ext` agrees with `CellImage64.image` on every base instruction except index `2989`,
and both images have empty embedded data. -/
structure PatchedImage (ext : Image) : Prop where
  data_empty : ext.data = []
  agree : ∀ i < 3524, i ≠ 2989 → ext.code[i]? = CellImage64.image.code[i]?

/-- Every access permitted by `base` (with empty data) is permitted by `ext`. -/
def RegionsSub (base ext : MemoryRegions) : Prop :=
  ∀ addr width,
    (regionContains base.input addr width ||
     regionContains base.output addr width ||
     regionContains base.scratch addr width) = true →
    (regionContains ext.input addr width ||
     regionContains ext.output addr width ||
     regionContains ext.scratch addr width) = true

/-- An aligned word `target` is outside all three regions of `base` if no valid
aligned store within `base` can touch the doubleword at `target`. -/
def OutsideRegions (base : MemoryRegions) (target : Word) : Prop :=
  ∀ addr width,
    (regionContains base.input addr width ||
     regionContains base.output addr width ||
     regionContains base.scratch addr width) = true →
    0 < width → addr % width = 0 → width ≤ 8 →
    (BitVec.ofNat 64 addr &&& ~~~7#64) ≠ target

/-- Tight base regions whose scratch ends strictly at `heap + CellLayout64.scratchBytes`. -/
def tightRegions (p k a b : Nat) : MemoryRegions :=
  { input := (DIMENSION_INPUT_BASE, inputBytes p k)
    output := (riscvDimensionOutputBase p k, outputBytes p k a b)
    scratch := (riscvDimensionOutputBase p k + outputBytes p k a b, scratchBytes) }

theorem regionsSub_of_scratch_le {base ext : MemoryRegions}
    (hi : ext.input = base.input) (ho : ext.output = base.output)
    (hs1 : ext.scratch.1 = base.scratch.1) (hs2 : base.scratch.2 ≤ ext.scratch.2) :
    RegionsSub base ext := by
  intro addr width h
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · left; left; rwa [hi]
  · left; right; rwa [ho]
  · right
    simp only [regionContains, decide_eq_true_eq] at h ⊢
    omega

theorem tightRegions_sub {p k S a b : Nat} {img : Image}
    (hscratch : scratchBytes ≤ (dimensionRegions p k img S a b).scratch.2) :
    RegionsSub (tightRegions p k a b) (dimensionRegions p k img S a b) :=
  regionsSub_of_scratch_le rfl rfl rfl hscratch

theorem outsideRegions_of_above {base : MemoryRegions} {bound : Nat} {target : Word}
    (hi : base.input.1 + base.input.2 ≤ bound)
    (ho : base.output.1 + base.output.2 ≤ bound)
    (hs : base.scratch.1 + base.scratch.2 ≤ bound)
    (habove : bound ≤ target.toNat) :
    OutsideRegions base target := by
  intro addr width hperm hpos _ _ heq
  simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at hperm
  have hlt : addr < bound := by omega
  have hmask : (BitVec.ofNat 64 addr &&& ~~~7#64).toNat ≤ addr := by
    have h1 := toNat_and_mask7_le (BitVec.ofNat 64 addr)
    have h2 : (BitVec.ofNat 64 addr).toNat ≤ addr := Nat.mod_le _ _
    omega
  have hval := congrArg BitVec.toNat heq
  omega

theorem tightRegions_outside_above {p k a b : Nat} {target : Word}
    (habove : riscvDimensionOutputBase p k + outputBytes p k a b + scratchBytes ≤ target.toNat) :
    OutsideRegions (tightRegions p k a b) target := by
  apply outsideRegions_of_above (bound := riscvDimensionOutputBase p k + outputBytes p k a b + scratchBytes)
  · dsimp only [tightRegions]; unfold riscvDimensionOutputBase; omega
  · dsimp only [tightRegions]; omega
  · dsimp only [tightRegions]; omega
  · exact habove

/-! ## Single-Step Memory Preservation and Region Monotonicity -/

private theorem permits_empty_data {base : MemoryRegions} {img : Image} (hdata : img.data = [])
    (addr width : Nat) (hw : 0 < width) (store : Bool) :
    base.permits img addr width store =
      (regionContains base.input addr width ||
       regionContains base.output addr width ||
       regionContains base.scratch addr width) := by
  unfold MemoryRegions.permits
  have hro : regionContains (dataBase img, img.data.length) addr width = false := by
    unfold regionContains dataBase
    rw [hdata]
    simp only [List.length_nil, Nat.sub_zero, Nat.add_zero, decide_eq_false_iff_not]
    intro ⟨h1, h2⟩
    omega
  simp [hro]

theorem instructionMemoryAllowed_mono {base ext : MemoryRegions} {img1 img2 : Image}
    (hsub : RegionsSub base ext) (hd1 : img1.data = []) (hd2 : img2.data = [])
    (s : State) (instr : Instruction)
    (hok : instructionMemoryAllowed (some base) img1 s instr = true) :
    instructionMemoryAllowed (some ext) img2 s instr = true := by
  cases instr with
  | word _ _ _ _ => rfl
  | sraiw _ _ _ => rfl
  | base op =>
    cases op <;> simp only [instructionMemoryAllowed, memAccess] at hok ⊢
    all_goals
      (rw [permits_empty_data hd1 _ _ (by decide)] at hok
       rw [permits_empty_data hd2 _ _ (by decide)]
       exact hsub _ _ hok)

private theorem mem_eq_of_setByte_ne (s : State) (addr target : Word) (v : BitVec 8)
    (hne : alignToDword addr ≠ target) :
    (s.setByte addr v).getMem target = s.getMem target := by
  unfold MachineState.setByte
  exact MachineState.getMem_setMem_ne hne.symm

private theorem mem_eq_of_setHalfword_ne (s : State) (addr target : Word) (v : BitVec 16)
    (hne : alignToDword addr ≠ target) :
    (s.setHalfword addr v).getMem target = s.getMem target := by
  unfold MachineState.setHalfword
  exact MachineState.getMem_setMem_ne hne.symm

private theorem mem_eq_of_setWord32_ne (s : State) (addr target : Word) (v : BitVec 32)
    (hne : alignToDword addr ≠ target) :
    (s.setWord32 addr v).getMem target = s.getMem target := by
  unfold MachineState.setWord32
  exact MachineState.getMem_setMem_ne hne.symm

theorem ordinaryStep_frame_outside {base : MemoryRegions} {img : Image} (hd : img.data = [])
    {s next : State} {instr : Instruction}
    (hallow : instructionMemoryAllowed (some base) img s instr = true)
    (hstep : ordinaryStep s instr = some next)
    {target : Word} (hout : OutsideRegions base target) :
    next.getMem target = s.getMem target := by
  cases instr with
  | word op rd rs1 rs2 =>
    simp only [ordinaryStep, Option.some.injEq] at hstep
    subst next
    simp only [MachineState.getMem, MachineState.setPC, MachineState.setReg]
    split <;> rfl
  | sraiw rd rs shift =>
    simp only [ordinaryStep, Option.some.injEq] at hstep
    subst next
    simp only [MachineState.getMem, MachineState.setPC, MachineState.setReg]
    split <;> rfl
  | base op =>
    cases op with
    | ECALL | EBREAK | CSRS _ _ | LI _ _ | MV _ _ | NOP =>
      simp [ordinaryStep] at hstep
    | SD rs1 rs2 off =>
      simp only [instructionMemoryAllowed, memAccess] at hallow
      rw [permits_empty_data hd _ _ (by decide)] at hallow
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, accessValid, Bool.and_eq_true,
        decide_eq_true_eq] at hstep
      split at hstep
      · rename_i hval
        simp only [Option.some.injEq] at hstep
        subst next
        have hne := hout _ 8 hallow (by decide) hval.2 (by decide)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hne
        have hal : alignToDword (s.getReg rs1 + signExtend12 off) = s.getReg rs1 + signExtend12 off :=
          alignToDword_of_aligned8 _ hval.2
        unfold alignToDword at hal
        rw [hal] at hne
        exact MachineState.getMem_setMem_ne hne.symm
      · cases hstep
    | SW rs1 rs2 off =>
      simp only [instructionMemoryAllowed, memAccess] at hallow
      rw [permits_empty_data hd _ _ (by decide)] at hallow
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, accessValid, Bool.and_eq_true,
        decide_eq_true_eq] at hstep
      split at hstep
      · rename_i hval
        simp only [Option.some.injEq] at hstep
        subst next
        have hne := hout _ 4 hallow (by decide) hval.2 (by decide)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hne
        exact mem_eq_of_setWord32_ne s _ target _ hne
      · cases hstep
    | SH rs1 rs2 off =>
      simp only [instructionMemoryAllowed, memAccess] at hallow
      rw [permits_empty_data hd _ _ (by decide)] at hallow
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, accessValid, Bool.and_eq_true,
        decide_eq_true_eq] at hstep
      split at hstep
      · rename_i hval
        simp only [Option.some.injEq] at hstep
        subst next
        have hne := hout _ 2 hallow (by decide) hval.2 (by decide)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hne
        exact mem_eq_of_setHalfword_ne s _ target _ hne
      · cases hstep
    | SB rs1 rs2 off =>
      simp only [instructionMemoryAllowed, memAccess] at hallow
      rw [permits_empty_data hd _ _ (by decide)] at hallow
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, accessValid, Bool.and_eq_true,
        decide_eq_true_eq] at hstep
      split at hstep
      · rename_i hval
        simp only [Option.some.injEq] at hstep
        subst next
        have hne := hout _ 1 hallow (by decide) hval.2 (by decide)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hne
        exact mem_eq_of_setByte_ne s _ target _ hne
      · cases hstep
    | _ =>
        simp only [ordinaryStep] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep
          subst next
          simp only [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setReg]
          first | done | (split <;> rfl)
        · cases hstep

/-! ## Step Peeling for `ControlLoop64.Cps` -/

private theorem charge_inj {r1 r2 : Execution} {c : Nat}
    (h : r1.charge c = r2.charge c) : r1 = r2 := by
  cases r1; cases r2
  simp only [Execution.charge, Execution.mk.injEq] at h
  rcases h with ⟨rfl, rfl, hc⟩
  congr 1; omega

private theorem cps_zero_eq {img : Image} {regs : Option MemoryRegions} {s t : State} {cycles : Nat}
    (h : Cps img regs s t 0 cycles) : s = t ∧ cycles = 0 := by
  have h0 := h 0
  simp only [execute, Execution.charge, Execution.mk.injEq] at h0
  exact ⟨h0.2.1, by omega⟩

private theorem execute_succ_of_ne_ecall {img : Image} {regs : Option MemoryRegions} {s : State}
    {instr : Instruction} (hfetch : fetch img s = some instr) (hne : instr ≠ .base .ECALL) (k : Nat) :
    execute img (k + 1) s regs =
      match instructionMemoryAllowed regs img s instr with
      | true =>
        match ordinaryStep s instr with
        | none => { exit := .failure, state := s, cycles := 1 }
        | some next => (execute img k next regs).charge (instructionCycles instr)
      | false => { exit := .spaceViolation, state := s, cycles := 1 } := by
  cases instr with
  | base op =>
    cases op with
    | ECALL => exact absurd rfl hne
    | _ => (conv_lhs => unfold execute); rw [hfetch]; rfl
  | word _ _ _ _ => (conv_lhs => unfold execute); rw [hfetch]; rfl
  | sraiw _ _ _ => (conv_lhs => unfold execute); rw [hfetch]; rfl

private theorem execute_ordinary_step {img : Image} {regs : Option MemoryRegions}
    {s next : State} {instr : Instruction}
    (hfetch : fetch img s = some instr) (hne : instr ≠ .base .ECALL)
    (hallow : instructionMemoryAllowed regs img s instr = true)
    (hord : ordinaryStep s instr = some next) (fuel : Nat) :
    execute img (fuel + 1) s regs = (execute img fuel next regs).charge (instructionCycles instr) := by
  rw [execute_succ_of_ne_ecall hfetch hne, hallow, hord]

theorem cps_peel_step {img : Image} {regs : Option MemoryRegions} {s t : State} {k cycles : Nat}
    (h : Cps img regs s t (k + 1) cycles) :
    ∃ instr next cycles',
      fetch img s = some instr ∧
      instr ≠ .base .ECALL ∧
      instructionMemoryAllowed regs img s instr = true ∧
      ordinaryStep s instr = some next ∧
      cycles = instructionCycles instr + cycles' ∧
      Cps img regs next t k cycles' := by
  have h0 := h 0
  rw [Nat.add_zero] at h0
  change execute img (k + 1) s regs = { exit := .unfinished, state := t, cycles := cycles } at h0
  cases hfetch : fetch img s with
  | none =>
    unfold execute at h0
    rw [hfetch] at h0
    have hex := congrArg Execution.exit h0
    simp only [fetchFault] at hex
    split at hex <;> exact Exit.noConfusion hex
  | some instr =>
    by_cases hecall : instr = .base .ECALL
    · subst hecall
      unfold execute at h0
      rw [hfetch] at h0
      have hex := congrArg Execution.exit h0
      simp only [haltResult] at hex
      split at hex <;> exact Exit.noConfusion hex
    · rw [execute_succ_of_ne_ecall hfetch hecall] at h0
      cases hallow : instructionMemoryAllowed regs img s instr with
      | false =>
        rw [hallow] at h0
        exact Exit.noConfusion (congrArg Execution.exit h0)
      | true =>
        rw [hallow] at h0
        cases hord : ordinaryStep s instr with
        | none =>
          rw [hord] at h0
          exact Exit.noConfusion (congrArg Execution.exit h0)
        | some next =>
          rw [hord] at h0
          have hc : instructionCycles instr + (execute img k next regs).cycles = cycles :=
            congrArg Execution.cycles h0
          refine ⟨instr, next, cycles - instructionCycles instr, rfl, hecall,
            hallow, hord, by omega, ?_⟩
          intro fuel
          have hf := h fuel
          rw [show k + 1 + fuel = (k + fuel) + 1 by omega] at hf
          rw [execute_ordinary_step hfetch hecall hallow hord] at hf
          have hcharge : (execute img fuel t regs).charge cycles =
              ((execute img fuel t regs).charge (cycles - instructionCycles instr)).charge
                (instructionCycles instr) := by
            cases execute img fuel t regs
            simp only [Execution.charge, Execution.mk.injEq, true_and]
            omega
          rw [hcharge] at hf
          exact charge_inj hf

/-! ## Theorem 1: Region-Monotone + External Memory Frame -/

theorem region_monotone_frame {img : Image} {base ext : MemoryRegions}
    {s t : State} {steps cycles : Nat}
    (hd : img.data = []) (hsub : RegionsSub base ext)
    (hcps : Cps img (some base) s t steps cycles) :
    Cps img (some ext) s t steps cycles ∧
    (∀ target, OutsideRegions base target → t.getMem target = s.getMem target) := by
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, rfl⟩ := cps_zero_eq hcps
    refine ⟨fun fuel => by simp [Execution.charge], fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, hallow, hord, rfl, hrest⟩ := cps_peel_step hcps
    obtain ⟨hrest_ext, hrest_frame⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · intro fuel
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega]
      rw [execute_ordinary_step hfetch hne (instructionMemoryAllowed_mono hsub hd hd s instr hallow) hord]
      rw [hrest_ext fuel]
      cases execute img fuel t (some ext)
      simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
    · intro target hout
      exact (hrest_frame target hout).trans (ordinaryStep_frame_outside hd hallow hord hout)

/-! ## OutputTrap Invariant for `CellImage64.image` -/

private def outputLoopInstrs : List Instr :=
  [ .SD .x29 .x21 56, .LD .x21 .x29 56, .LD .x22 .x29 16, .BLTU .x21 .x22 8,
    .JAL .x0 100, .ADDI .x21 .x0 0, .SLLI .x21 .x21 7, .LD .x31 .x29 56,
    .ADD .x21 .x21 .x31, .ADDI .x18 .x0 0, .SLLI .x18 .x18 11, .ADDI .x18 .x18 311,
    .SLLI .x18 .x18 11, .ADDI .x18 .x18 1760, .ADDI .x31 .x0 0, .SLLI .x31 .x31 10,
    .ADDI .x31 .x31 32, .MUL .x31 .x21 .x31, .ADD .x31 .x29 .x31, .ADD .x18 .x18 .x31,
    .LD .x20 .x29 8, .LD .x21 .x29 56, .SLLI .x21 .x21 3, .ADD .x20 .x20 .x21,
    .JAL .x1 104, .LD .x21 .x29 56, .ADDI .x21 .x21 1, .SD .x29 .x21 56,
    .JAL .x0 (BitVec.ofInt 21 (-108)), .JAL .x0 1956 ]

private def outputWordInstrs : List Instr :=
  [ .LD .x2 .x18 (-16), .ADDI .x3 .x0 1, .LD .x4 .x18 0, .BEQ .x2 .x3 16,
    .LD .x2 .x18 8, .SLLI .x2 .x2 32, .ADD .x4 .x4 .x2, .LD .x2 .x18 (-8),
    .BEQ .x2 .x0 8, .SUB .x4 .x0 .x4, .SD .x20 .x4 0, .JALR .x0 .x1 0 ]

private def expandInstrs : List Instr :=
  [ .LD .x10 .x29 8, .SLLI .x11 .x30 3, .ADD .x11 .x11 .x10, .BEQ .x11 .x29 40,
    .ADDI .x12 .x29 0, .LD .x13 .x11 (-8), .SRLI .x14 .x13 63, .SUB .x14 .x0 .x14,
    .SD .x12 .x13 (-16), .SD .x12 .x14 (-8), .ADDI .x11 .x11 (-8), .ADDI .x12 .x12 (-16),
    .BNE .x11 .x10 (BitVec.ofInt 13 (-28)), .ADDI .x5 .x0 1, .ADDI .x10 .x0 0, .ECALL ]

private theorem slice_outputLoop :
    ((CellImage64.image.code.drop 2990).take 30).map decodeInstruction =
      outputLoopInstrs.map (some ∘ Instruction.base) := rfl

private theorem slice_outputWord :
    ((CellImage64.image.code.drop 3040).take 12).map decodeInstruction =
      outputWordInstrs.map (some ∘ Instruction.base) := rfl

private theorem slice_expand :
    ((CellImage64.image.code.drop 3508).take 16).map decodeInstruction =
      expandInstrs.map (some ∘ Instruction.base) := rfl

private theorem pcAt_add_four (i : Nat) : pcAt i + 4 = pcAt (i + 1) := by
  unfold pcAt
  have h4 : (4 : Word) = BitVec.ofNat 64 4 := rfl
  rw [h4, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

private def isSafeSeqOp : Instr → Bool
  | .LD .. | .SD .. | .ADDI .. | .ADD .. | .SUB .. | .SLLI .. | .SRLI .. | .MUL .. => true
  | _ => false

private def isSafeSeqNoX1 : Instr → Bool
  | .SD .. => true
  | .LD rd .. | .ADDI rd .. | .ADD rd .. | .SUB rd .. | .SLLI rd .. => rd != .x1
  | _ => false

private theorem ordinaryStep_seq_pc {s next : State} {op : Instr}
    (hseq : isSafeSeqOp op = true) (hord : ordinaryStep s (.base op) = some next) :
    next.pc = s.pc + 4 := by
  cases op <;> simp only [isSafeSeqOp, Bool.false_eq_true] at hseq
  all_goals
    simp only [ordinaryStep] at hord
    split at hord
    · simp only [Option.some.injEq] at hord
      rw [← hord]
      simp [execInstrBr, MachineState.setPC]
    · cases hord

private theorem ordinaryStep_seq_noX1 {s next : State} {op : Instr}
    (hseq : isSafeSeqNoX1 op = true) (hord : ordinaryStep s (.base op) = some next) :
    next.pc = s.pc + 4 ∧ next.getReg .x1 = s.getReg .x1 := by
  cases op with
  | SD rs1 rs2 off =>
    simp only [ordinaryStep] at hord
    split at hord
    · simp only [Option.some.injEq] at hord
      rw [← hord]
      exact ⟨by simp [execInstrBr, MachineState.setPC],
             by simp [execInstrBr, MachineState.getReg, MachineState.setPC, MachineState.setMem]⟩
    · cases hord
  | LD rd _ _ | ADDI rd _ _ | ADD rd _ _ | SUB rd _ _ | SLLI rd _ _ =>
    have hne : rd ≠ Reg.x1 := by simpa [isSafeSeqNoX1, bne_iff_ne] using hseq
    simp only [ordinaryStep] at hord
    split at hord
    · simp only [Option.some.injEq] at hord
      rw [← hord]
      refine ⟨by simp [execInstrBr, MachineState.setPC], ?_⟩
      simp only [execInstrBr, MachineState.getReg, MachineState.setPC]
      unfold MachineState.setReg
      split
      · rfl
      · simp [beq_iff_eq, hne.symm]
    · cases hord
  | _ => simp [isSafeSeqNoX1] at hseq

private theorem outputLoop_seq_check :
    ∀ k : Fin 30, k.val ≠ 3 → k.val ≠ 4 → k.val ≠ 24 → k.val ≠ 28 → k.val ≠ 29 →
      isSafeSeqOp outputLoopInstrs[k.val] = true := by decide

private theorem expand_seq_check :
    ∀ k : Fin 16, k.val ≠ 3 → k.val ≠ 12 → k.val ≠ 15 →
      isSafeSeqOp expandInstrs[k.val] = true := by decide

private theorem outputWord_seq_check :
    ∀ k : Fin 12, k.val ≠ 3 → k.val ≠ 8 → k.val ≠ 11 →
      isSafeSeqNoX1 outputWordInstrs[k.val] = true := by decide

private theorem fetch_base_idx (s : State) (i : Nat) (hi : i < 3524) (hpc : s.pc = pcAt i) :
    fetch CellImage64.image s = (CellImage64.image.code[i]?).bind decodeInstruction := by
  unfold fetch
  have hpc_nat : s.pc.toNat = 4096 + 4 * i := by
    rw [hpc]; unfold pcAt; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hpc_nat]
  have h1 : 0x1000 ≤ 4096 + 4 * i ∧ (4096 + 4 * i) % 4 = 0 := by omega
  have h2 : (4096 + 4 * i - 0x1000) / 4 = i := by omega
  rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), h2]
  cases CellImage64.image.code[i]? <;> rfl

private theorem fetch_outputLoop (s : State) (k : Nat) (hk : k < 30) (hpc : s.pc = pcAt (2990 + k)) :
    fetch CellImage64.image s = some (.base outputLoopInstrs[k]) := by
  rw [fetch_base_idx s (2990 + k) (by omega) hpc]
  exact CellImage64.decoded_slice CellImage64.image 2990 outputLoopInstrs slice_outputLoop k hk

private theorem fetch_outputWord (s : State) (k : Nat) (hk : k < 12) (hpc : s.pc = pcAt (3040 + k)) :
    fetch CellImage64.image s = some (.base outputWordInstrs[k]) := by
  rw [fetch_base_idx s (3040 + k) (by omega) hpc]
  exact CellImage64.decoded_slice CellImage64.image 3040 outputWordInstrs slice_outputWord k hk

private theorem fetch_expand (s : State) (k : Nat) (hk : k < 16) (hpc : s.pc = pcAt (3508 + k)) :
    fetch CellImage64.image s = some (.base expandInstrs[k]) := by
  rw [fetch_base_idx s (3508 + k) (by omega) hpc]
  exact CellImage64.decoded_slice CellImage64.image 3508 expandInstrs slice_expand k hk

/-- Set of machine states inside the output/expand/halt suffix of `CellImage64.image`.
Closed under every non-halting step and disjoint from `pcAt 2989` (and `< 2990`). -/
def OutputTrap (s : State) : Prop :=
  (∃ i, 2990 ≤ i ∧ i ≤ 3019 ∧ s.pc = pcAt i) ∨
  (∃ i, 3508 ≤ i ∧ i ≤ 3523 ∧ s.pc = pcAt i) ∨
  (∃ i, 3040 ≤ i ∧ i ≤ 3051 ∧ s.pc = pcAt i ∧ s.getReg .x1 = pcAt 3015)

theorem not_outputTrap_of_lt {s : State} {j : Nat} (hj : j < 2990) (hpc : s.pc = pcAt j) :
    ¬ OutputTrap s := by
  intro htrap
  have hpc_eq : ∀ i < 3600, pcAt j = pcAt i → j = i := by
    intro i hi h
    have hnat := congrArg BitVec.toNat h
    simp only [pcAt, BitVec.toNat_ofNat] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  rcases htrap with ⟨i, h1, h2, hi⟩ | ⟨i, h1, h2, hi⟩ | ⟨i, h1, h2, hi, _⟩
  · have := hpc_eq i (by omega) (hpc.symm.trans hi); omega
  · have := hpc_eq i (by omega) (hpc.symm.trans hi); omega
  · have := hpc_eq i (by omega) (hpc.symm.trans hi); omega

theorem outputTrap_fetch_eq {ext : Image} (hpatch : PatchedImage ext) {s : State}
    (htrap : OutputTrap s) :
    fetch ext s = fetch CellImage64.image s := by
  have hidx : ∃ i, i < 3524 ∧ i ≠ 2989 ∧ s.pc = pcAt i := by
    rcases htrap with ⟨i, h1, h2, hi⟩ | ⟨i, h1, h2, hi⟩ | ⟨i, h1, h2, hi, _⟩
    · exact ⟨i, by omega, by omega, hi⟩
    · exact ⟨i, by omega, by omega, hi⟩
    · exact ⟨i, by omega, by omega, hi⟩
  obtain ⟨i, hi, hne, hpc⟩ := hidx
  unfold fetch
  have hpc_nat : s.pc.toNat = 4096 + 4 * i := by
    rw [hpc]; unfold pcAt; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hpc_nat]
  have h1 : 0x1000 ≤ 4096 + 4 * i ∧ (4096 + 4 * i) % 4 = 0 := by omega
  have h2 : (4096 + 4 * i - 0x1000) / 4 = i := by omega
  simp only [ite_eq_left_iff.mpr (fun h => absurd h1 h), h2, hpatch.agree i hi hne]

private theorem ordinaryStep_plain_eq {s next : State} {op : Instr}
    (hord : ordinaryStep s (.base op) = some next)
    (hmem : memoryArgumentsValid s op = true)
    (hne : op ≠ .ECALL ∧ op ≠ .EBREAK ∧ (∀ a b, op ≠ .CSRS a b) ∧
           (∀ a b, op ≠ .LI a b) ∧ (∀ a b, op ≠ .MV a b) ∧ op ≠ .NOP) :
    next = execInstrBr s op := by
  cases op <;> simp only [ordinaryStep, hmem, ↓reduceIte, Option.some.injEq] at hord
  all_goals first | exact hord.symm | (exfalso; simp_all)

theorem outputTrap_step {s next : State} {instr : Instruction}
    (htrap : OutputTrap s)
    (hfetch : fetch CellImage64.image s = some instr)
    (hne : instr ≠ .base .ECALL)
    (hord : ordinaryStep s instr = some next) :
    OutputTrap next := by
  rcases htrap with ⟨i, h1, h2, hpc⟩ | ⟨i, h1, h2, hpc⟩ | ⟨i, h1, h2, hpc, hlink⟩
  · -- Case 1: i ∈ [2990..3019]
    have hk : i - 2990 < 30 := by omega
    have hpc' : s.pc = pcAt (2990 + (i - 2990)) := by rw [hpc]; congr 1; omega
    have hf := fetch_outputLoop s (i - 2990) hk hpc'
    rw [hf] at hfetch
    injection hfetch with hinstr; subst hinstr
    generalize hj : i - 2990 = j at hk hpc' hord
    by_cases h3 : j = 3
    · subst h3
      have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputLoopInstrs])
      subst next; left; simp only [outputLoopInstrs, List.getElem_cons_succ, List.getElem_cons_zero,
        execInstrBr, MachineState.setPC, hpc']
      split
      · exact ⟨2995, by omega, by omega, by rfl⟩
      · exact ⟨2994, by omega, by omega, by rfl⟩
    · by_cases h4 : j = 4
      · subst h4
        have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputLoopInstrs])
        subst next; left; refine ⟨3019, by omega, by omega, ?_⟩
        simp [outputLoopInstrs, execInstrBr, hpc']; rfl
      · by_cases h24 : j = 24
        · subst h24
          have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputLoopInstrs])
          subst next; right; right; refine ⟨3040, by omega, by omega, ?_, ?_⟩
          · simp [outputLoopInstrs, execInstrBr, hpc']; rfl
          · simp [outputLoopInstrs, execInstrBr, MachineState.getReg, MachineState.setReg,
              MachineState.setPC, hpc']; rfl
        · by_cases h28 : j = 28
          · subst h28
            have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputLoopInstrs])
            subst next; left; refine ⟨2991, by omega, by omega, ?_⟩
            simp [outputLoopInstrs, execInstrBr, hpc']; rfl
          · by_cases h29 : j = 29
            · subst h29
              have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputLoopInstrs])
              subst next; right; left; refine ⟨3508, by omega, by omega, ?_⟩
              simp [outputLoopInstrs, execInstrBr, hpc']; rfl
            · have hseq := outputLoop_seq_check ⟨j, hk⟩ h3 h4 h24 h28 h29
              have hpc_next := ordinaryStep_seq_pc hseq hord
              left; refine ⟨2990 + j + 1, by omega, by omega, ?_⟩
              rw [hpc_next, hpc', pcAt_add_four]
  · -- Case 2: i ∈ [3508..3523]
    have hk : i - 3508 < 16 := by omega
    have hpc' : s.pc = pcAt (3508 + (i - 3508)) := by rw [hpc]; congr 1; omega
    have hf := fetch_expand s (i - 3508) hk hpc'
    rw [hf] at hfetch
    injection hfetch with hinstr; subst hinstr
    generalize hj : i - 3508 = j at hk hpc' hord hne
    by_cases h3 : j = 3
    · subst h3
      have hnext := ordinaryStep_plain_eq hord rfl (by simp [expandInstrs])
      subst next; right; left; simp only [expandInstrs, List.getElem_cons_succ, List.getElem_cons_zero,
        execInstrBr, MachineState.setPC, hpc']
      split
      · exact ⟨3521, by omega, by omega, by rfl⟩
      · exact ⟨3512, by omega, by omega, by rfl⟩
    · by_cases h12 : j = 12
      · subst h12
        have hnext := ordinaryStep_plain_eq hord rfl (by simp [expandInstrs])
        subst next; right; left; simp only [expandInstrs, List.getElem_cons_succ, List.getElem_cons_zero,
          execInstrBr, MachineState.setPC, hpc']
        split
        · exact ⟨3513, by omega, by omega, by rfl⟩
        · exact ⟨3521, by omega, by omega, by rfl⟩
      · by_cases h15 : j = 15
        · subst h15
          exact absurd rfl hne
        · have hseq := expand_seq_check ⟨j, hk⟩ h3 h12 h15
          have hpc_next := ordinaryStep_seq_pc hseq hord
          right; left; refine ⟨3508 + j + 1, by omega, by omega, ?_⟩
          rw [hpc_next, hpc', pcAt_add_four]
  · -- Case 3: i ∈ [3040..3051] with x1 = pcAt 3015
    have hk : i - 3040 < 12 := by omega
    have hpc' : s.pc = pcAt (3040 + (i - 3040)) := by rw [hpc]; congr 1; omega
    have hf := fetch_outputWord s (i - 3040) hk hpc'
    rw [hf] at hfetch
    injection hfetch with hinstr; subst hinstr
    generalize hj : i - 3040 = j at hk hpc' hord
    by_cases h3 : j = 3
    · subst h3
      have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputWordInstrs])
      subst next; right; right; simp only [outputWordInstrs, List.getElem_cons_succ,
        List.getElem_cons_zero, execInstrBr]
      split
      · refine ⟨3047, by omega, by omega, ?_, hlink⟩; simp [MachineState.setPC, hpc']; rfl
      · refine ⟨3044, by omega, by omega, ?_, hlink⟩; simp [MachineState.setPC, hpc']; rfl
    · by_cases h8 : j = 8
      · subst h8
        have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputWordInstrs])
        subst next; right; right; simp only [outputWordInstrs, List.getElem_cons_succ,
          List.getElem_cons_zero, execInstrBr]
        split
        · refine ⟨3050, by omega, by omega, ?_, hlink⟩; simp [MachineState.setPC, hpc']; rfl
        · refine ⟨3049, by omega, by omega, ?_, hlink⟩; simp [MachineState.setPC, hpc']; rfl
      · by_cases h11 : j = 11
        · subst h11
          have hnext := ordinaryStep_plain_eq hord rfl (by simp [outputWordInstrs])
          subst next; left; refine ⟨3015, by omega, by omega, ?_⟩
          simp only [outputWordInstrs, List.getElem_cons_succ, List.getElem_cons_zero,
            execInstrBr, MachineState.setPC, hlink]
          rfl
        · have hseq := outputWord_seq_check ⟨j, hk⟩ h3 h8 h11
          obtain ⟨hpc_next, hx1_next⟩ := ordinaryStep_seq_noX1 hseq hord
          right; right; refine ⟨3040 + j + 1, by omega, by omega, ?_, hx1_next.trans hlink⟩
          rw [hpc_next, hpc', pcAt_add_four]

theorem outputTrap_cps {regs : Option MemoryRegions} {s t : State} {steps cycles : Nat}
    (htrap : OutputTrap s) (hcps : Cps CellImage64.image regs s t steps cycles) :
    OutputTrap t := by
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, _⟩ := cps_zero_eq hcps
    exact htrap
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, _, hord, _, hrest⟩ := cps_peel_step hcps
    exact ih (outputTrap_step htrap hfetch hne hord) hrest

private theorem fetch_base_2989 (s : State) (hpc : s.pc = pcAt 2989) :
    fetch CellImage64.image s = some (.base (.ADDI .x21 .x0 0)) := by
  rw [fetch_base_idx s 2989 (by decide) hpc]
  rfl

private theorem fetch_ext_of_ne_2989 {ext : Image} (hpatch : PatchedImage ext)
    {s : State} {instr : Instruction}
    (hfetch : fetch CellImage64.image s = some instr) (hne : s.pc ≠ pcAt 2989) :
    fetch ext s = some instr := by
  unfold fetch at hfetch ⊢
  split at hfetch
  · rename_i halign
    have hidx_lt : (s.pc.toNat - 0x1000) / 4 < 3524 := by
      cases hget : CellImage64.image.code[(s.pc.toNat - 0x1000) / 4]? with
      | none => rw [hget] at hfetch; cases hfetch
      | some _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        rw [CellImage64.code_length] at hlt
        exact hlt
    have hidx_ne : (s.pc.toNat - 0x1000) / 4 ≠ 2989 := by
      intro heq
      apply hne
      apply BitVec.eq_of_toNat_eq
      have : (pcAt 2989).toNat = 4096 + 4 * 2989 := by rfl
      omega
    rw [ite_eq_left_iff.mpr (fun h => absurd halign h), hpatch.agree _ hidx_lt hidx_ne]
    exact hfetch
  · cases hfetch

/-! ## Theorem 2: Image-Extension + Region-Monotone + Frame Transport for Core (0..2989 / 337..2989) -/

theorem transport_core {ext : Image} {base extRegs : MemoryRegions}
    {s t : State} {steps cycles : Nat}
    (hpatch : PatchedImage ext) (hsub : RegionsSub base extRegs)
    (hcps : Cps CellImage64.image (some base) s t steps cycles)
    (hnot_trap : ¬ OutputTrap t) :
    Cps ext (some extRegs) s t steps cycles ∧
    (∀ target, OutsideRegions base target → t.getMem target = s.getMem target) := by
  induction steps generalizing s cycles with
  | zero =>
    obtain ⟨rfl, rfl⟩ := cps_zero_eq hcps
    refine ⟨fun fuel => by simp [Execution.charge], fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨instr, next, cycles', hfetch, hne, hallow, hord, rfl, hrest⟩ := cps_peel_step hcps
    have hpc_ne : s.pc ≠ pcAt 2989 := by
      intro heq
      have hf := fetch_base_2989 s heq
      rw [hf] at hfetch
      injection hfetch with hi; subst hi
      have hnext : next = execInstrBr s (.ADDI .x21 .x0 0) :=
        ordinaryStep_plain_eq hord rfl (by simp)
      have htrap_next : OutputTrap next := by
        left; refine ⟨2990, by omega, by omega, ?_⟩
        rw [hnext]; simp [execInstrBr, heq]; rfl
      exact hnot_trap (outputTrap_cps htrap_next hrest)
    have hfetch_ext := fetch_ext_of_ne_2989 hpatch hfetch hpc_ne
    have hallow_ext := instructionMemoryAllowed_mono hsub CellImage64.data_empty hpatch.data_empty s instr hallow
    obtain ⟨hrest_ext, hrest_frame⟩ := ih hrest
    refine ⟨?_, ?_⟩
    · intro fuel
      rw [show k + 1 + fuel = (k + fuel) + 1 by omega]
      rw [execute_ordinary_step hfetch_ext hne hallow_ext hord]
      rw [hrest_ext fuel]
      cases execute ext fuel t (some extRegs)
      simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
    · intro target hout
      exact (hrest_frame target hout).trans
        (ordinaryStep_frame_outside CellImage64.data_empty hallow hord hout)

/-! ## Theorem 3: Image-Extension + Region-Monotone Transport for Output (2990..HALT) -/

theorem transport_output_trap {ext : Image} {base extRegs : MemoryRegions}
    {s last : State} {steps cycles : Nat}
    (hpatch : PatchedImage ext) (hsub : RegionsSub base extRegs)
    (htrap : OutputTrap s)
    (hrun : ∀ extra, execute CellImage64.image (steps + extra) s (some base) =
      { exit := .success, state := last, cycles := cycles }) :
    ∀ extra, execute ext (steps + extra) s (some extRegs) =
      { exit := .success, state := last, cycles := cycles } := by
  induction steps generalizing s cycles with
  | zero =>
    have h0 := hrun 0
    simp only [execute] at h0
    exact Exit.noConfusion (congrArg Execution.exit h0)
  | succ k ih =>
    have h0 := hrun 0
    rw [Nat.add_zero] at h0
    have hfetch_eq := outputTrap_fetch_eq hpatch htrap
    cases hfetch : fetch CellImage64.image s with
    | none =>
      unfold execute at h0
      rw [hfetch] at h0
      have hex := congrArg Execution.exit h0
      simp only [fetchFault] at hex
      split at hex <;> exact Exit.noConfusion hex
    | some instr =>
      by_cases hecall : instr = .base .ECALL
      · subst hecall
        unfold execute at h0
        rw [hfetch] at h0
        intro extra
        rw [show k + 1 + extra = (k + extra) + 1 by omega]
        unfold execute
        rw [hfetch_eq, hfetch]
        exact h0
      · rw [execute_succ_of_ne_ecall hfetch hecall] at h0
        cases hallow : instructionMemoryAllowed (some base) CellImage64.image s instr with
        | false =>
          rw [hallow] at h0
          exact Exit.noConfusion (congrArg Execution.exit h0)
        | true =>
          rw [hallow] at h0
          cases hord : ordinaryStep s instr with
          | none =>
            rw [hord] at h0
            exact Exit.noConfusion (congrArg Execution.exit h0)
          | some next =>
            rw [hord] at h0
            have hc : instructionCycles instr + (execute CellImage64.image k next (some base)).cycles = cycles :=
              congrArg Execution.cycles h0
            have hnext_trap := outputTrap_step htrap hfetch hecall hord
            have hnext_run : ∀ extra, execute CellImage64.image (k + extra) next (some base) =
                { exit := .success, state := last, cycles := cycles - instructionCycles instr } := by
              intro extra
              have he := hrun extra
              rw [show k + 1 + extra = (k + extra) + 1 by omega] at he
              rw [execute_ordinary_step hfetch hecall hallow hord] at he
              have hch : ({ exit := .success, state := last, cycles := cycles } : Execution) =
                  ({ exit := .success, state := last, cycles := cycles - instructionCycles instr } : Execution).charge
                    (instructionCycles instr) := by
                simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
              rw [hch] at he
              exact charge_inj he
            have hih := ih hnext_trap hnext_run
            have hallow_ext := instructionMemoryAllowed_mono hsub CellImage64.data_empty hpatch.data_empty s instr hallow
            intro extra
            rw [show k + 1 + extra = (k + extra) + 1 by omega]
            rw [execute_ordinary_step (hfetch_eq.trans hfetch) hecall hallow_ext hord]
            rw [hih extra]
            simp only [Execution.charge, Execution.mk.injEq, true_and]; omega

/-- Peel the displaced `ADDI x21, x0, 0` at `pcAt 2989` from `CellOuter64.output_wide_at`
and transport the remaining `2990..HALT` execution directly to `ext` and `extRegs`. -/
theorem transport_output {ext : Image} {base extRegs : MemoryRegions}
    {s last : State} {steps cycles : Nat}
    (hpatch : PatchedImage ext) (hsub : RegionsSub base extRegs)
    (hpc : s.pc = pcAt 2990) (hx21 : s.getReg .x21 = 0)
    (hrun : ∀ extra, execute CellImage64.image (steps + extra) (s.setPC (pcAt 2989)) (some base) =
      { exit := .success, state := last, cycles := cycles }) :
    1 ≤ steps ∧ 1 ≤ cycles ∧
    ∀ extra, execute ext ((steps - 1) + extra) s (some extRegs) =
      { exit := .success, state := last, cycles := cycles - 1 } := by
  cases steps with
  | zero =>
    have h0 := hrun 0
    simp only [execute] at h0
    exact Exit.noConfusion (congrArg Execution.exit h0)
  | succ k =>
    have hstep1 : execInstrBr (s.setPC (pcAt 2989)) (.ADDI .x21 .x0 0) = s := by
      cases s with
      | mk regs mem code pc pub priv inp ib =>
        simp only [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg] at hx21 hpc ⊢
        have hregs : (fun r' => if (r' == Reg.x21) = true then 0#64 + signExtend12 0 else regs r') = regs := by
          funext r'
          by_cases hr : r' = .x21
          · subst hr; simp [signExtend12, hx21]
          · simp [beq_iff_eq, hr]
        have hpc' : pcAt 2989 + 4 = pc := by rw [hpc]; rfl
        simp only [hregs, hpc']
    have hf2989 : fetch CellImage64.image (s.setPC (pcAt 2989)) = some (.base (.ADDI .x21 .x0 0)) :=
      fetch_base_2989 _ rfl
    have hord2989 : ordinaryStep (s.setPC (pcAt 2989)) (.base (.ADDI .x21 .x0 0)) = some s := by
      change some (execInstrBr (s.setPC (pcAt 2989)) (.ADDI .x21 .x0 0)) = some s
      rw [hstep1]
    have hc_ge : 1 ≤ cycles := by
      have h0 := hrun 0
      rw [Nat.add_zero] at h0
      rw [execute_ordinary_step hf2989 (by intro hh; cases hh) rfl hord2989] at h0
      have hc := congrArg Execution.cycles h0
      change 1 + (execute CellImage64.image k s (some base)).cycles = cycles at hc
      omega
    have hrest : ∀ extra, execute CellImage64.image (k + extra) s (some base) =
        { exit := .success, state := last, cycles := cycles - 1 } := by
      intro extra
      have he := hrun extra
      rw [show k + 1 + extra = (k + extra) + 1 by omega] at he
      rw [execute_ordinary_step hf2989 (by intro hh; cases hh) rfl hord2989] at he
      have hch : ({ exit := .success, state := last, cycles := cycles } : Execution) =
          ({ exit := .success, state := last, cycles := cycles - 1 } : Execution).charge 1 := by
        simp only [Execution.charge, Execution.mk.injEq, true_and]; omega
      rw [hch] at he
      exact charge_inj he
    have htrap : OutputTrap s := Or.inl ⟨2990, by omega, by omega, hpc⟩
    refine ⟨by omega, hc_ge, ?_⟩
    simpa only [Nat.add_sub_cancel] using transport_output_trap hpatch hsub htrap hrest

end HermiteSVP.Bkz.Transport

#print axioms HermiteSVP.Bkz.Transport.region_monotone_frame
#print axioms HermiteSVP.Bkz.Transport.transport_core
#print axioms HermiteSVP.Bkz.Transport.transport_output
