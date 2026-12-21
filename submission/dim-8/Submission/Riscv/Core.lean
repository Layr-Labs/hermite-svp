import Challenge
import InputLayout
import RiscvCandidate.Execution
import Submission.Riscv.Code

/-!
# RV64IM Execution Core, Step Lemmas, and Memory Layout for Native `dim-8` LLL

Provides:
1. `Runs` and `RunsLe` (step/cycle-bounded deterministic guarded execution).
2. Single-instruction step lemmas for every RV64IM instruction used in `Code.lean`.
3. `ValidEnv` capturing the `dim-8` ABI memory regions (`input`, `output`, `scratch`),
   pairwise disjointness, alignment, and `MemoryRegions.permits` lemmas.
4. `MemEqOutside` and `RegsEqOutside` framing combinators.
-/

namespace HermiteSVP.LLL.RiscvCore

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.LLL.Code

/-- Instruction address for code index `idx`. -/
def pcAddr (idx : Nat) : Word := BitVec.ofNat 64 (0x1000 + 4 * idx)

lemma pcAddr_toNat {idx : Nat} (h : idx < 2 ^ 41) :
    (pcAddr idx).toNat = 0x1000 + 4 * idx := by
  unfold pcAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  omega

lemma pcAddr_add4 {idx : Nat} (h : idx < 2 ^ 40) :
    pcAddr idx + 4 = pcAddr (idx + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, pcAddr_toNat (by omega), pcAddr_toNat (by omega)]
  have h4 : (4 : Word).toNat = 4 := rfl
  rw [h4, Nat.mod_eq_of_lt (by omega)]
  omega

lemma pcAddr_add4_bv {idx : Nat} (h : idx < 2 ^ 40) :
    pcAddr idx + 4#64 = pcAddr (idx + 1) :=
  pcAddr_add4 h

lemma pcAddr_add_sext13 {idx target : Nat} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40)
    (heq : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int)) :
    pcAddr idx + signExtend13 imm = pcAddr target := by
  apply BitVec.eq_of_toNat_eq
  have hsext : (signExtend13 imm).toInt = imm.toInt := by
    unfold signExtend13
    rw [BitVec.toInt_signExtend_of_le (by decide)]
  have h1 : (pcAddr idx + signExtend13 imm).toNat =
      ((pcAddr idx).toNat + (signExtend13 imm).toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have h2 : ((signExtend13 imm).toNat : Int) % (2 ^ 64 : Int) = (signExtend13 imm).toInt % (2 ^ 64 : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have h3 : (((((pcAddr idx).toNat + (signExtend13 imm).toNat) % 2 ^ 64 : Nat) : Int)) =
      (((0x1000 + 4 * idx : Int) + imm.toInt) % (2 ^ 64 : Int)) := by
    rw [pcAddr_toNat (by omega)]
    omega
  rw [h1, pcAddr_toNat (idx := target) (by omega)]
  have h4 : (0x1000 + 4 * target : Int) % (2 ^ 64 : Int) = (0x1000 + 4 * target : Int) := by
    rw [Int.emod_eq_of_lt] <;> omega
  rw [heq, h4] at h3
  exact Int.ofNat.inj h3

lemma pcAddr_add_sext21 {idx target : Nat} {imm : BitVec 21}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40)
    (heq : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int)) :
    pcAddr idx + signExtend21 imm = pcAddr target := by
  apply BitVec.eq_of_toNat_eq
  have hsext : (signExtend21 imm).toInt = imm.toInt := by
    unfold signExtend21
    rw [BitVec.toInt_signExtend_of_le (by decide)]
  have h1 : (pcAddr idx + signExtend21 imm).toNat =
      ((pcAddr idx).toNat + (signExtend21 imm).toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have h2 : ((signExtend21 imm).toNat : Int) % (2 ^ 64 : Int) = (signExtend21 imm).toInt % (2 ^ 64 : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have h3 : (((((pcAddr idx).toNat + (signExtend21 imm).toNat) % 2 ^ 64 : Nat) : Int)) =
      (((0x1000 + 4 * idx : Int) + imm.toInt) % (2 ^ 64 : Int)) := by
    rw [pcAddr_toNat (by omega)]
    omega
  rw [h1, pcAddr_toNat (idx := target) (by omega)]
  have h4 : (0x1000 + 4 * target : Int) % (2 ^ 64 : Int) = (0x1000 + 4 * target : Int) := by
    rw [Int.emod_eq_of_lt] <;> omega
  rw [heq, h4] at h3
  exact Int.ofNat.inj h3

lemma pcAddr_jalr0 {idx : Nat} (hidx : idx < 2 ^ 40) :
    (pcAddr idx + signExtend12 0) &&& ~~~1#64 = pcAddr idx := by
  have h0 : signExtend12 0 = (0#64 : Word) := by decide
  rw [h0, BitVec.add_zero]
  have hnat := pcAddr_toNat (by omega : idx < 2 ^ 41)
  have heven : (pcAddr idx).toNat % 2 = 0 := by omega
  ext i
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  by_cases hi : i = 0
  · subst hi
    have hlsb : (pcAddr idx)[0] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [heven]
    simp [hlsb]
  · have h1 : (1#64 : Word)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      have hto : (1#64 : Word).toNat = 1 := rfl
      rw [hto]
      cases i with
      | zero => contradiction
      | succ j =>
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt : 1 < 2 ^ (j + 1) := by
          have : 2 ≤ 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := j); omega
          omega
        rw [Nat.div_eq_of_lt hlt]; rfl
    simp [h1]

/-! ## Guarded Deterministic Execution Relation -/

/-- Exact step/cycle execution relation under `some regions`. -/
def Runs (regions : MemoryRegions) (s t : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) s (some regions) =
    (execute image fuel t (some regions)).charge cycles

/-- Cycle-bounded execution relation (automatically tracks `steps ≤ cycles ≤ maxCycles`). -/
def RunsLe (regions : MemoryRegions) (s t : State) (maxCycles : Nat) : Prop :=
  ∃ steps cycles, steps ≤ cycles ∧ cycles ≤ maxCycles ∧ Runs regions s t steps cycles

lemma Runs.zero (regions : MemoryRegions) (s : State) : Runs regions s s 0 0 := by
  intro fuel; simp [charge_zero]

lemma Runs.trans {regions : MemoryRegions} {s m t : State} {s1 c1 s2 c2 : Nat}
    (h1 : Runs regions s m s1 c1) (h2 : Runs regions m t s2 c2) :
    Runs regions s t (s1 + s2) (c1 + c2) := by
  intro fuel; rw [Nat.add_assoc, h1, h2, charge_add]

lemma RunsLe.zero (regions : MemoryRegions) (s : State) : RunsLe regions s s 0 :=
  ⟨0, 0, le_rfl, le_rfl, Runs.zero regions s⟩

lemma RunsLe.trans {regions : MemoryRegions} {s m t : State} {c1 c2 : Nat}
    (h1 : RunsLe regions s m c1) (h2 : RunsLe regions m t c2) :
    RunsLe regions s t (c1 + c2) := by
  rcases h1 with ⟨s1, cy1, hsc1, hle1, hr1⟩
  rcases h2 with ⟨s2, cy2, hsc2, hle2, hr2⟩
  exact ⟨s1 + s2, cy1 + cy2, Nat.add_le_add hsc1 hsc2, Nat.add_le_add hle1 hle2, hr1.trans hr2⟩

lemma RunsLe.weaken {regions : MemoryRegions} {s t : State} {c1 c2 : Nat}
    (h : RunsLe regions s t c1) (hle : c1 ≤ c2) : RunsLe regions s t c2 := by
  rcases h with ⟨steps, cycles, hsc, hcy, hr⟩
  exact ⟨steps, cycles, hsc, le_trans hcy hle, hr⟩

lemma RunsLe.ofRuns {regions : MemoryRegions} {s t : State} {steps cycles : Nat}
    (h : Runs regions s t steps cycles) (hsc : steps ≤ cycles) : RunsLe regions s t cycles :=
  ⟨steps, cycles, hsc, le_rfl, h⟩

lemma execute_allowed_step (regions : MemoryRegions) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

lemma Runs.ordinary {regions : MemoryRegions} {instruction : Instruction} {s next : State}
    (fetched : fetch image s = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image s instruction = true)
    (stepped : ordinaryStep s instruction = some next) :
    Runs regions s next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions instruction s next fuel fetched allowed stepped

lemma RunsLe.halt_success {regions : MemoryRegions} {s t : State} {maxCycles W : Nat}
    (hrun : RunsLe regions s t maxCycles)
    (hfetch : fetch image t = some (.base .ECALL))
    (hreg5 : t.getReg .x5 = 1) (hreg10 : t.getReg .x10 = 0)
    (hW : maxCycles + 1 ≤ W) :
    (execute image W s (some regions)).exit = .success ∧
    (execute image W s (some regions)).state = t ∧
    (execute image W s (some regions)).cycles ≤ W := by
  rcases hrun with ⟨steps, cycles, hsc, hle, hr⟩
  have hsplit : W = steps + ((W - steps - 1) + 1) := by omega
  rw [hsplit, hr]
  simp only [execute, hfetch, haltResult, hreg5, hreg10, Bool.and_self, Execution.charge]
  refine ⟨by decide, trivial, by omega⟩

/-! ## Register & Memory Framing Helpers -/

/-- Two states agree on all registers not in `clobbered`. -/
def RegsEqOutside (clobbered : List Reg) (s1 s2 : State) : Prop :=
  ∀ r : Reg, r ∉ clobbered → s2.getReg r = s1.getReg r

/-- Two states agree on all memory addresses outside `[lo, hi)`. -/
def MemEqOutside (lo hi : Nat) (s1 s2 : State) : Prop :=
  ∀ a : Word, ¬ (lo ≤ a.toNat ∧ a.toNat < hi) → s2.getMem a = s1.getMem a

/-- Two states agree on all memory addresses. -/
def MemEq (s1 s2 : State) : Prop :=
  ∀ a : Word, s2.getMem a = s1.getMem a

lemma RegsEqOutside.refl (C : List Reg) (s : State) : RegsEqOutside C s s :=
  fun _ _ => rfl

lemma RegsEqOutside.trans {C : List Reg} {s1 s2 s3 : State}
    (h1 : RegsEqOutside C s1 s2) (h2 : RegsEqOutside C s2 s3) : RegsEqOutside C s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

lemma RegsEqOutside.mono {C1 C2 : List Reg} {s1 s2 : State}
    (hsub : ∀ r, r ∈ C1 → r ∈ C2) (h : RegsEqOutside C1 s1 s2) : RegsEqOutside C2 s1 s2 :=
  fun r hr => h r (fun h1 => hr (hsub r h1))

lemma MemEqOutside.refl (lo hi : Nat) (s : State) : MemEqOutside lo hi s s :=
  fun _ _ => rfl

lemma MemEqOutside.trans {lo hi : Nat} {s1 s2 s3 : State}
    (h1 : MemEqOutside lo hi s1 s2) (h2 : MemEqOutside lo hi s2 s3) : MemEqOutside lo hi s1 s3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

lemma MemEqOutside.ofMemEq {lo hi : Nat} {s1 s2 : State} (h : MemEq s1 s2) :
    MemEqOutside lo hi s1 s2 :=
  fun a _ => h a

lemma MemEqOutside.mono {lo1 hi1 lo2 hi2 : Nat} {s1 s2 : State}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (h : MemEqOutside lo1 hi1 s1 s2) :
    MemEqOutside lo2 hi2 s1 s2 :=
  fun a ha => h a (fun h1 => ha ⟨le_trans hlo h1.1, lt_of_lt_of_le h1.2 hhi⟩)

lemma RegsEqOutside.setPC_right {C : List Reg} {s1 s2 : State} {pc : Word}
    (h : RegsEqOutside C s1 s2) : RegsEqOutside C s1 (s2.setPC pc) := h

lemma MemEqOutside.setPC_right {lo hi : Nat} {s1 s2 : State} {pc : Word}
    (h : MemEqOutside lo hi s1 s2) : MemEqOutside lo hi s1 (s2.setPC pc) := h

@[simp] lemma getReg_setPC (s : State) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := rfl

@[simp] lemma getMem_setPC (s : State) (pc a : Word) :
    (s.setPC pc).getMem a = s.getMem a := rfl

@[simp] lemma getMem_setReg (s : State) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  unfold MachineState.setReg MachineState.getMem; split <;> rfl

@[simp] lemma getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

@[simp] lemma pc_setPC (s : State) (pc : Word) : (s.setPC pc).pc = pc := rfl

lemma getReg_setReg_ne (s : State) {rd r : Reg} (v : Word) (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  unfold MachineState.setReg MachineState.getReg
  split
  · rfl
  · split
    · rfl
    · simp [hne]

lemma getReg_setReg_self (s : State) {rd : Reg} (v : Word) (hne : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v := by
  unfold MachineState.setReg MachineState.getReg
  simp [hne]

lemma getReg_setReg_eq (s : State) (rd r : Reg) (v : Word) :
    (s.setReg rd v).getReg r = if r = .x0 then 0 else if r = rd then v else s.getReg r := by
  unfold MachineState.setReg MachineState.getReg
  by_cases h0 : r = .x0
  · subst h0; split <;> simp
  · by_cases hrd0 : rd = .x0
    · subst hrd0; simp [h0]
    · simp [h0, hrd0]

@[simp] lemma getReg_x0 (s : State) : s.getReg .x0 = 0 := by
  unfold MachineState.getReg; simp

lemma getMem_setMem_self (s : State) (a v : Word) :
    (s.setMem a v).getMem a = v := by
  simp [MachineState.getMem, MachineState.setMem]

lemma getMem_setMem_ne (s : State) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem, hne]

lemma getMem_setMem_eq (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

/-! ## Single-Instruction Step Lemmas -/

lemma accessValid_word {addr : Word} (hbound : addr.toNat + 8 ≤ MEMORY_BYTES)
    (halign : addr.toNat % 8 = 0) : accessValid addr 8 = true := by
  simp [accessValid, rangeValid, hbound, halign]

lemma step_nonMem {regions : MemoryRegions} {s : State} {idx : Nat} {op : Instr}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base op))
    (hnomem : memAccess s op = none)
    (hord : ordinaryStep s (.base op) = some (execInstrBr s op))
    (hcyc : 1 ≤ instructionCycles (.base op)) :
    RunsLe regions s (execInstrBr s op) (instructionCycles (.base op)) := by
  have hfetch : fetch image s = some (.base op) := fetch_of_code image s idx _ hidx hpc hdec
  have hallow : instructionMemoryAllowed (some regions) image s (.base op) = true := by
    simp [instructionMemoryAllowed, hnomem]
  exact RunsLe.ofRuns (Runs.ordinary hfetch hallow hord) hcyc

lemma step_ADDI {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .ADDI rd rs1 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_ORI {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {imm : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ORI rd rs1 imm))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 ||| signExtend12 imm)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .ORI rd rs1 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_SLLI {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .SLLI rd rs1 sh) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_SRLI {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRLI rd rs1 sh))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 >>> sh.toNat)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .SRLI rd rs1 sh) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_SRAI {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {sh : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SRAI rd rs1 sh))) :
    RunsLe regions s ((s.setReg rd (BitVec.sshiftRight (s.getReg rs1) sh.toNat)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .SRAI rd rs1 sh) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_ADD {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .ADD rd rs1 rs2) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_SUB {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .SUB rd rs1 rs2) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_OR {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .OR rd rs1 rs2) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_SLTU {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLTU rd rs1 rs2))) :
    RunsLe regions s ((s.setReg rd (if BitVec.ult (s.getReg rs1) (s.getReg rs2) then 1 else 0)).setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .SLTU rd rs1 rs2) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_MUL {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2))) :
    RunsLe regions s ((s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC (pcAddr (idx + 1))) 2 := by
  have h := step_nonMem (regions := regions) (op := .MUL rd rs1 rs2) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_MULHU {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.MULHU rd rs1 rs2))) :
    RunsLe regions s ((s.setReg rd (rv64_mulhu (s.getReg rs1) (s.getReg rs2))).setPC (pcAddr (idx + 1))) 2 := by
  have h := step_nonMem (regions := regions) (op := .MULHU rd rs1 rs2) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_LD {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {off : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (hbound : (s.getReg rs1 + signExtend12 off).toNat + 8 ≤ MEMORY_BYTES)
    (halign : (s.getReg rs1 + signExtend12 off).toNat % 8 = 0)
    (hperm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true) :
    RunsLe regions s ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (pcAddr (idx + 1))) 1 := by
  have hfetch : fetch image s = some (.base (.LD rd rs1 off)) := fetch_of_code image s idx _ hidx hpc hdec
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.LD rd rs1 off)) = true := by
    simp only [instructionMemoryAllowed, memAccess]; exact hperm
  have hvalid : memoryArgumentsValid s (.LD rd rs1 off) = true := by
    simp only [memoryArgumentsValid, memAccess]; exact accessValid_word hbound halign
  have hord : ordinaryStep s (.base (.LD rd rs1 off)) = some (execInstrBr s (.LD rd rs1 off)) := by
    simp [ordinaryStep, hvalid]
  have h := RunsLe.ofRuns (Runs.ordinary hfetch hallow hord) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_SD {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {off : BitVec 12}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (hbound : (s.getReg rs1 + signExtend12 off).toNat + 8 ≤ MEMORY_BYTES)
    (halign : (s.getReg rs1 + signExtend12 off).toNat % 8 = 0)
    (hperm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true) :
    RunsLe regions s ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (pcAddr (idx + 1))) 1 := by
  have hfetch : fetch image s = some (.base (.SD rs1 rs2 off)) := fetch_of_code image s idx _ hidx hpc hdec
  have hallow : instructionMemoryAllowed (some regions) image s (.base (.SD rs1 rs2 off)) = true := by
    simp only [instructionMemoryAllowed, memAccess]; exact hperm
  have hvalid : memoryArgumentsValid s (.SD rs1 rs2 off) = true := by
    simp only [memoryArgumentsValid, memAccess]; exact accessValid_word hbound halign
  have hord : ordinaryStep s (.base (.SD rs1 rs2 off)) = some (execInstrBr s (.SD rs1 rs2 off)) := by
    simp [ordinaryStep, hvalid]
  have h := RunsLe.ofRuns (Runs.ordinary hfetch hallow hord) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_BEQ_taken {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 imm)))
    (heq_pc : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int))
    (hcond : s.getReg rs1 = s.getReg rs2) :
    RunsLe regions s (s.setPC (pcAddr target)) 1 := by
  have h := step_nonMem (regions := regions) (op := .BEQ rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add_sext13 hidx htgt heq_pc, instructionCycles] using h

lemma step_BEQ_notTaken {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 imm)))
    (hcond : s.getReg rs1 ≠ s.getReg rs2) :
    RunsLe regions s (s.setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .BEQ rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  have hne : (s.getReg rs1 == s.getReg rs2) = false := beq_false_of_ne hcond
  simpa [execInstrBr, hpc, hne, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_BNE_taken {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 imm)))
    (heq_pc : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int))
    (hcond : s.getReg rs1 ≠ s.getReg rs2) :
    RunsLe regions s (s.setPC (pcAddr target)) 1 := by
  have h := step_nonMem (regions := regions) (op := .BNE rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  have hne : (s.getReg rs1 != s.getReg rs2) = true := bne_iff_ne.mpr hcond
  simpa [execInstrBr, hpc, hne, pcAddr_add_sext13 hidx htgt heq_pc, instructionCycles] using h

lemma step_BNE_notTaken {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 imm)))
    (hcond : s.getReg rs1 = s.getReg rs2) :
    RunsLe regions s (s.setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .BNE rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_BLT_taken {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 imm)))
    (heq_pc : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) :
    RunsLe regions s (s.setPC (pcAddr target)) 1 := by
  have h := step_nonMem (regions := regions) (op := .BLT rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add_sext13 hidx htgt heq_pc, instructionCycles] using h

lemma step_BLT_notTaken {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 imm)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) :
    RunsLe regions s (s.setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .BLT rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_BGE_taken {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 imm)))
    (heq_pc : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = false) :
    RunsLe regions s (s.setPC (pcAddr target)) 1 := by
  have h := step_nonMem (regions := regions) (op := .BGE rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add_sext13 hidx htgt heq_pc, instructionCycles] using h

lemma step_BGE_notTaken {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BGE rs1 rs2 imm)))
    (hcond : BitVec.slt (s.getReg rs1) (s.getReg rs2) = true) :
    RunsLe regions s (s.setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .BGE rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_BLTU_taken {regions : MemoryRegions} {s : State} {idx target : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 imm)))
    (heq_pc : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int))
    (hcond : BitVec.ult (s.getReg rs1) (s.getReg rs2) = true) :
    RunsLe regions s (s.setPC (pcAddr target)) 1 := by
  have h := step_nonMem (regions := regions) (op := .BLTU rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add_sext13 hidx htgt heq_pc, instructionCycles] using h

lemma step_BLTU_notTaken {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {imm : BitVec 13}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 imm)))
    (hcond : BitVec.ult (s.getReg rs1) (s.getReg rs2) = false) :
    RunsLe regions s (s.setPC (pcAddr (idx + 1))) 1 := by
  have h := step_nonMem (regions := regions) (op := .BLTU rs1 rs2 imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, hcond, pcAddr_add4_bv hidx, instructionCycles] using h

lemma step_JAL {regions : MemoryRegions} {s : State} {idx target : Nat} {rd : Reg} {imm : BitVec 21}
    (hidx : idx < 2 ^ 40) (htgt : target < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL rd imm)))
    (heq_pc : ((0x1000 + 4 * idx : Int) + imm.toInt) = (0x1000 + 4 * target : Int)) :
    RunsLe regions s ((s.setReg rd (pcAddr (idx + 1))).setPC (pcAddr target)) 1 := by
  have h := step_nonMem (regions := regions) (op := .JAL rd imm) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  simpa [execInstrBr, hpc, pcAddr_add4_bv hidx, pcAddr_add_sext21 hidx htgt heq_pc, instructionCycles] using h

lemma step_JALR_ret {regions : MemoryRegions} {s : State} {idx retIdx : Nat} {rs1 : Reg}
    (hidx : idx < 2 ^ 40) (hret : retIdx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 rs1 0)))
    (hreg : s.getReg rs1 = pcAddr retIdx) :
    RunsLe regions s (s.setPC (pcAddr retIdx)) 1 := by
  have h := step_nonMem (regions := regions) (op := .JALR .x0 rs1 0) hidx hpc hdec rfl
    (by simp [ordinaryStep, memoryArgumentsValid, memAccess]) (by simp [instructionCycles])
  have hx0 : ∀ v, s.setReg .x0 v = s := fun _ => rfl
  rw [execInstrBr, hreg, hx0, pcAddr_jalr0 hret] at h
  simpa [instructionCycles] using h

/-! ## BitVec Arithmetic Helpers -/

lemma rv64_mulhu_toNat (a b : Word) :
    (rv64_mulhu a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold rv64_mulhu
  have hlt : a.toNat * b.toNat < 2 ^ 128 := by
    have ha := a.isLt; have hb := b.isLt
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by decide
  have hq : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hlt
  have ha128 : (BitVec.zeroExtend 128 a).toNat = a.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))]
  have hb128 : (BitVec.zeroExtend 128 b).toNat = b.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))]
  have hmul : (BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha128, hb128, Nat.mod_eq_of_lt hlt]
  have hshr : ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    rw [BitVec.toNat_ushiftRight, hmul, Nat.shiftRight_eq_div_pow]
  rw [BitVec.truncate, BitVec.toNat_setWidth, hshr, Nat.mod_eq_of_lt hq]

lemma word_mul_decomp (a b : Word) :
    a.toNat * b.toNat = (a * b).toNat + 2 ^ 64 * (rv64_mulhu a b).toNat := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat]
  have h := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

lemma sltu_carry (a b : Word) :
    (if BitVec.ult (a + b) a then (1 : Nat) else 0) = (a.toNat + b.toNat) / 2 ^ 64 ∧
    (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  constructor
  · simp only [BitVec.ult, hadd]
    by_cases h : a.toNat + b.toNat < 2 ^ 64
    · have hm : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat := Nat.mod_eq_of_lt h
      have hd : (a.toNat + b.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt h
      rw [hm, hd, decide_eq_false (by omega)]; rfl
    · have hm : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
      have hd : (a.toNat + b.toNat) / 2 ^ 64 = 1 := by omega
      rw [hm, hd, decide_eq_true (by omega)]; rfl
  · exact hadd

lemma sltu_borrow (a b : Word) :
    (if BitVec.ult a b then (1 : Nat) else 0) = (if a.toNat < b.toNat then 1 else 0) ∧
    (a - b).toNat + (if a.toNat < b.toNat then 0 else 2 ^ 64) = a.toNat + 2 ^ 64 - b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  constructor
  · simp [BitVec.ult]
  · rw [hsub]; split <;> omega

lemma signExtend12_ofNat_small {n : Nat} (hn : n < 2048) :
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toInt_eq
  unfold signExtend12
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 12 by omega),
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  rw [if_pos (by omega), if_pos (by omega)]

/-! ## Memory Environment for Native `dim-8` LLL -/

def SPACE_BOUND : Nat := 56128

lemma image_code_length : image.code.length = 768 := by
  simp only [image, RiscvArtifact.image,
    RiscvArtifact.code_join_4_0, RiscvArtifact.code_join_3_0,
    RiscvArtifact.code_join_2_0, RiscvArtifact.code_join_2_1, RiscvArtifact.code_join_2_2,
    RiscvArtifact.code_join_1_0, RiscvArtifact.code_join_1_1, RiscvArtifact.code_join_1_2,
    RiscvArtifact.code_join_1_3, RiscvArtifact.code_join_1_4, RiscvArtifact.code_join_1_5,
    RiscvArtifact.code_join_0_0, RiscvArtifact.code_join_0_1, RiscvArtifact.code_join_0_2,
    RiscvArtifact.code_join_0_3, RiscvArtifact.code_join_0_4, RiscvArtifact.code_join_0_5,
    RiscvArtifact.code_join_0_6, RiscvArtifact.code_join_0_7, RiscvArtifact.code_join_0_8,
    RiscvArtifact.code_join_0_9, RiscvArtifact.code_join_0_10, RiscvArtifact.code_join_0_11,
    List.length_map, List.length_append]
  decide

lemma image_data_length : image.data.length = 0 := rfl

lemma image_byteSize : image.byteSize = 3072 := by
  unfold Image.byteSize
  rw [image_code_length, image_data_length]

lemma inputLimbs_dim8 {p : Nat} (hp0 : 0 < p) (hp8 : p ≤ 8) : inputLimbs p = 1 := by
  interval_cases p <;> decide

lemma outputLimbs_dim8 {p : Nat} (hp0 : 0 < p) (hp8 : p ≤ 8) :
    outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by
  interval_cases p <;> decide

/-- Bundled memory layout invariants for any `(p, k)` with `1 ≤ k ≤ p ≤ 8`. -/
structure ValidEnv (p k : Nat) (regions : MemoryRegions) : Prop where
  hk0 : 0 < k
  hkp : k ≤ p
  hp8 : p ≤ 8
  hregions : regions = dimensionRegions p k image SPACE_BOUND GAMMA_NUM GAMMA_DEN

namespace ValidEnv

variable {p k : Nat} {regions : MemoryRegions}

lemma scratch_size (env : ValidEnv p k regions) :
    SCRATCH_BYTES ≤ regions.scratch.2 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le env.hk0 env.hkp
  have hiw := inputLimbs_dim8 hp0 env.hp8
  have how := outputLimbs_dim8 hp0 env.hp8
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  rw [env.hregions]
  simp only [dimensionRegions, fixedSpaceBits, inputBytes, outputBytes, hiw, how,
    WORD_BITS, SPACE_BOUND, SCRATCH_BYTES, image_byteSize]
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  omega

lemma scratch_base_eq (env : ValidEnv p k regions) :
    regions.scratch.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le env.hk0 env.hkp
  have hiw := inputLimbs_dim8 hp0 env.hp8
  have how := outputLimbs_dim8 hp0 env.hp8
  rw [env.hregions]
  simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, hiw, how]

lemma scratch_base_align (env : ValidEnv p k regions) :
    regions.scratch.1 % 8 = 0 := by
  rw [env.scratch_base_eq]; unfold DIMENSION_INPUT_BASE; omega

lemma scratch_end_lt (env : ValidEnv p k regions) :
    regions.scratch.1 + SCRATCH_BYTES < 2 ^ 30 := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  rw [env.scratch_base_eq]; unfold DIMENSION_INPUT_BASE SCRATCH_BYTES; omega

/-- Any 8-byte-aligned address in `[scratchBase, scratchBase + SCRATCH_BYTES)` is valid and permitted. -/
lemma scratch_access (env : ValidEnv p k regions) {off : Nat}
    (hoff : off + 8 ≤ SCRATCH_BYTES) (halign : off % 8 = 0) (store : Bool) :
    let addr : Word := BitVec.ofNat 64 (regions.scratch.1 + off)
    addr.toNat = regions.scratch.1 + off ∧
    addr.toNat + 8 ≤ MEMORY_BYTES ∧
    addr.toNat % 8 = 0 ∧
    regions.permits image addr.toNat 8 store = true := by
  have hlt := env.scratch_end_lt
  have hsz := env.scratch_size
  have hal := env.scratch_base_align
  have hnat : (BitVec.ofNat 64 (regions.scratch.1 + off)).toNat = regions.scratch.1 + off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  refine ⟨hnat, ?_, ?_, ?_⟩
  · rw [hnat]; unfold MEMORY_BYTES; omega
  · rw [hnat]; omega
  · rw [hnat]
    have hcont : regionContains regions.scratch (regions.scratch.1 + off) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]; omega
    simp [MemoryRegions.permits, hcont]

/-- Any matrix entry `B[r, c]` (`r < k, c < k`) at `DIMENSION_INPUT_BASE + 8 + 8*(r*k + c)` is valid and permitted. -/
lemma b_access (env : ValidEnv p k regions) {r c : Nat} (hr : r < k) (hc : c < k) (store : Bool) :
    let addr : Word := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c))
    addr.toNat = DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c) ∧
    addr.toNat + 8 ≤ MEMORY_BYTES ∧
    addr.toNat % 8 = 0 ∧
    regions.permits image addr.toNat 8 store = true := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le env.hk0 env.hkp
  have hiw := inputLimbs_dim8 hp0 env.hp8
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hidx : r * k + c < k * k := by
    have h1 : (r + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have h2 : r * k + k = (r + 1) * k := by rw [Nat.succ_mul]
    omega
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  have hnat : (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c))).toNat =
      DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; unfold DIMENSION_INPUT_BASE; omega
  refine ⟨hnat, ?_, ?_, ?_⟩
  · rw [hnat]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega
  · rw [hnat]; unfold DIMENSION_INPUT_BASE; omega
  · rw [hnat, env.hregions]
    have hcont : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
        (DIMENSION_INPUT_BASE + 8 + 8 * (r * k + c)) 8 = true := by
      simp only [regionContains, inputBytes, hiw, decide_eq_true_eq]; omega
    simp [MemoryRegions.permits, dimensionRegions, hcont]

/-- Any output entry `out[r]` (`r < k`) at `regions.output.1 + 8*r` is valid and permitted. -/
lemma out_access (env : ValidEnv p k regions) {r : Nat} (hr : r < k) (store : Bool) :
    let addr : Word := BitVec.ofNat 64 (regions.output.1 + 8 * r)
    addr.toNat = regions.output.1 + 8 * r ∧
    addr.toNat + 8 ≤ MEMORY_BYTES ∧
    addr.toNat % 8 = 0 ∧
    regions.permits image addr.toNat 8 store = true := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le env.hk0 env.hkp
  have hiw := inputLimbs_dim8 hp0 env.hp8
  have how := outputLimbs_dim8 hp0 env.hp8
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  have hout : regions.output.1 = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    rw [env.hregions]; simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, hiw]
  have hnat : (BitVec.ofNat 64 (regions.output.1 + 8 * r)).toNat = regions.output.1 + 8 * r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; rw [hout]; unfold DIMENSION_INPUT_BASE; omega
  refine ⟨hnat, ?_, ?_, ?_⟩
  · rw [hnat, hout]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega
  · rw [hnat, hout]; unfold DIMENSION_INPUT_BASE; omega
  · rw [hnat, env.hregions]
    have hcont : regionContains (riscvDimensionOutputBase p k, outputBytes p k GAMMA_NUM GAMMA_DEN)
        (riscvDimensionOutputBase p k + 8 * r) 8 = true := by
      simp only [regionContains, outputBytes, how, decide_eq_true_eq]; omega
    simp [MemoryRegions.permits, dimensionRegions, hcont]

/-- Disjointness between `B` (`input`), `output`, and `scratch`. -/
lemma regions_disjoint (env : ValidEnv p k regions) :
    DIMENSION_INPUT_BASE + 8 + 8 * (k * k) = regions.output.1 ∧
    regions.output.1 + 8 * k = regions.scratch.1 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le env.hk0 env.hkp
  have hiw := inputLimbs_dim8 hp0 env.hp8
  have how := outputLimbs_dim8 hp0 env.hp8
  rw [env.hregions]
  simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, hiw, how]
  omega

end ValidEnv

end HermiteSVP.LLL.RiscvCore
