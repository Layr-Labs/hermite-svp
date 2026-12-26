import InputLayout
import RiscvCandidate.Execution
import Submission.Blichfeldt1914

section _mod_Submission_Input

namespace HermiteSVP.Starter

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles`,
then leaves all remaining fuel to its continuation. -/
def GuardedRuns (regions : MemoryRegions) (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) : GuardedRuns regions image state state 0 0 := by
  intro fuel
  simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions image start middle steps₁ cycles₁)
    (second : GuardedRuns regions image middle finish steps₂ cycles₂) :
    GuardedRuns regions image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

/-- One checked ordinary instruction with its precise modeled price. -/
theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions image state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

/-- HALT success requires the exact syscall and exit status from the contract. -/
theorem execute_guarded_halt_success (regions : MemoryRegions) (image : Image) (state : State) (fuel : Nat)
    (fetched : fetch image state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute image (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem GuardedRuns.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions image finish extra fetched halt status]
  rfl

/-- Through cutoff four the input format uses one signed limb per entry. -/
theorem initial_firstColumn {p n : Nat} (image : Image) (basis : Basis n)
    (hn : n ≤ p) (hp : p ≤ 4) (S : Nat) (i : Fin n) :
    (riscvDimensionInitial p image basis S 262144 1).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + n * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  have width : inputLimbs p = 1 := by interval_cases p <;> decide
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hn image basis S 262144 1 i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

end HermiteSVP.Starter

end _mod_Submission_Input

section _mod_Submission_RiscvAsm

/-! Reusable RV64IM single-step, existential hiding, and `BigInt` memory helpers
for the universal `L`-limb exact Bareiss delta-LLL + integer SVP solver. -/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Read 64-bit word at byte address `a`. -/
abbrev rdW (s : State) (a : Nat) : BitVec 64 := s.getMem (BitVec.ofNat 64 a)

/-- Unsigned value of `L` little-endian 64-bit limbs at byte address `ptr`. -/
def getU (s : State) (ptr L : Nat) : Nat :=
  ∑ i ∈ Finset.range L, (rdW s (ptr + 8 * i)).toNat * 2 ^ (64 * i)

/-- Signed two's-complement value of `L` little-endian 64-bit limbs at byte address `ptr`. -/
def getS (s : State) (ptr L : Nat) : Int :=
  let u := getU s ptr L
  if u < 2 ^ (64 * L - 1) then (u : Int) else (u : Int) - (2 ^ (64 * L) : Nat)

theorem getU_zero (s : State) (ptr : Nat) : getU s ptr 0 = 0 := by simp [getU]

theorem getU_succ (s : State) (ptr L : Nat) :
    getU s ptr (L + 1) = getU s ptr L + (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) := by
  simp [getU, Finset.sum_range_succ]

theorem getU_lt (s : State) (ptr L : Nat) : getU s ptr L < 2 ^ (64 * L) := by
  induction L with
  | zero => simp [getU]
  | succ L ih =>
    rw [getU_succ]
    have hw : (rdW s (ptr + 8 * L)).toNat < 2 ^ 64 := (rdW s (ptr + 8 * L)).isLt
    have hmul : (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) ≤ (2 ^ 64 - 1) * 2 ^ (64 * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : 2 ^ (64 * (L + 1)) = 2 ^ 64 * 2 ^ (64 * L) := by
      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    omega

theorem getU_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getU s' ptr L = getU s ptr L := by
  unfold getU
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem getS_congr {s s' : State} {ptr L : Nat}
    (h : ∀ i, i < L → rdW s' (ptr + 8 * i) = rdW s (ptr + 8 * i)) :
    getS s' ptr L = getS s ptr L := by
  unfold getS; rw [getU_congr h]

theorem getU_eq_zero_iff (s : State) (ptr L : Nat) :
    getU s ptr L = 0 ↔ ∀ i, i < L → rdW s (ptr + 8 * i) = 0#64 := by
  induction L with
  | zero => simp [getU]
  | succ L ih =>
    rw [getU_succ]
    constructor
    · intro h i hi
      have h1 : getU s ptr L = 0 := by omega
      have h2 : (rdW s (ptr + 8 * L)).toNat * 2 ^ (64 * L) = 0 := by omega
      by_cases he : i = L
      · subst he
        have hp : 2 ^ (64 * i) ≠ 0 := by positivity
        have hz : (rdW s (ptr + 8 * i)).toNat = 0 := (mul_eq_zero.mp h2).resolve_right hp
        exact BitVec.eq_of_toNat_eq hz
      · exact (ih.mp h1) i (by omega)
    · intro h
      have h1 := ih.mpr fun i hi => h i (by omega)
      have h2 : rdW s (ptr + 8 * L) = 0#64 := h L (by omega)
      simp [h1, h2]

theorem mem_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl

theorem access_word8 {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (BitVec.ofNat 64 address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (BitVec.ofNat 64 address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

/-- Non-memory ordinary RV64IM instruction step (`ADD`, `SUB`, `MUL`, `MULHU`, branches, jumps, etc.). -/
theorem step_pure {regions : MemoryRegions} {s : State} {idx : Nat} {instr : Instr}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hnomem : memAccess s instr = none)
    (hnotbad : ¬∃ c r, instr = .CSRS c r)
    (hnotctrl : instr ≠ .ECALL ∧ instr ≠ .EBREAK)
    (hnotpseudo : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP) :
    GuardedRuns regions image s (execInstrBr s instr) 1 (instructionCycles (.base instr)) := by
  apply GuardedRuns.ordinary (fetch_of_code image s idx (.base instr) hidx hpc hdec)
  · simp [instructionMemoryAllowed, hnomem]
  · cases instr <;> simp_all [ordinaryStep, memoryArgumentsValid, memAccess]

/-- Doubleword load (`LD rd, off(rs1)`). -/
theorem step_ld {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 false = true) :
    GuardedRuns regions image s (execInstrBr s (.LD rd rs1 off)) 1 1 := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.LD rd rs1 off)) hidx hpc hdec)
  · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true
    rw [haddr, hnat]; exact hperm
  · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
    rw [haddr, access_word8 hmem halign]; rfl

/-- Doubleword store (`SD rs1, rs2, off`). -/
theorem step_sd {regions : MemoryRegions} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 true = true) :
    GuardedRuns regions image s (execInstrBr s (.SD rs1 rs2 off)) 1 1 := by
  have h64 : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  have hnat : (BitVec.ofNat 64 addr).toNat = addr :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  apply GuardedRuns.ordinary (fetch_of_code image s idx (.base (.SD rs1 rs2 off)) hidx hpc hdec)
  · change regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true
    rw [haddr, hnat]; exact hperm
  · change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
    rw [haddr, access_word8 hmem halign]; rfl

/-- Weakening a `GuardedRuns` cycle count bound to upper bounds on steps and cycles. -/
def GuardedRunsLe (regions : MemoryRegions) (start finish : State)
    (stepBound cycleBound : Nat) : Prop :=
  ∃ steps cycles, steps ≤ stepBound ∧ cycles ≤ cycleBound ∧
    GuardedRuns regions image start finish steps cycles

theorem GuardedRunsLe.of_exact {regions : MemoryRegions} {start finish : State}
    {steps cycles : Nat} (h : GuardedRuns regions image start finish steps cycles) :
    GuardedRunsLe regions start finish steps cycles :=
  ⟨steps, cycles, le_rfl, le_rfl, h⟩

theorem GuardedRunsLe.zero {regions : MemoryRegions} (s : State) :
    GuardedRunsLe regions s s 0 0 :=
  GuardedRunsLe.of_exact (GuardedRuns.zero regions image s)

theorem GuardedRunsLe.thenDo {regions : MemoryRegions} {s0 s1 s2 : State}
    {st1 cy1 st2 cy2 : Nat}
    (h1 : GuardedRunsLe regions s0 s1 st1 cy1)
    (h2 : GuardedRunsLe regions s1 s2 st2 cy2) :
    GuardedRunsLe regions s0 s2 (st1 + st2) (cy1 + cy2) := by
  obtain ⟨a1, c1, ha1, hc1, r1⟩ := h1
  obtain ⟨a2, c2, ha2, hc2, r2⟩ := h2
  exact ⟨a1 + a2, c1 + c2, by omega, by omega, r1.thenDo r2⟩

theorem GuardedRunsLe.mono {regions : MemoryRegions} {s0 s1 : State}
    {st1 cy1 st2 cy2 : Nat}
    (h : GuardedRunsLe regions s0 s1 st1 cy1) (hst : st1 ≤ st2) (hcy : cy1 ≤ cy2) :
    GuardedRunsLe regions s0 s1 st2 cy2 := by
  obtain ⟨a, c, ha, hc, r⟩ := h
  exact ⟨a, c, ha.trans hst, hc.trans hcy, r⟩

theorem GuardedRunsLe.halt_success {regions : MemoryRegions} {s0 sf : State}
    {st cy W : Nat} (h : GuardedRunsLe regions s0 sf st cy) (hst : st + 1 ≤ W) (hcy : cy + 1 ≤ W)
    (hfetch : fetch image sf = some (.base .ECALL))
    (hx5 : sf.getReg .x5 = 1#64) (hx10 : sf.getReg .x10 = 0#64) :
    let res := execute image W s0 (some regions)
    res.exit = .success ∧ res.state = sf ∧ res.cycles ≤ W := by
  obtain ⟨a, c, ha, hc, r⟩ := h
  have hW_eq : W = a + ((W - a - 1) + 1) := by omega
  have hrun := r.halt_success hfetch hx5 hx10 (W - a - 1)
  rw [← hW_eq] at hrun
  dsimp only
  rw [hrun]
  exact ⟨rfl, rfl, by dsimp; omega⟩

/-- Memory read after `SD` at a different aligned 8-byte address. -/
theorem rdW_exec_sd_ne {s : State} {rs1 rs2 : Reg} {off : BitVec 12} {addr a : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (haddr_lt : addr < 2 ^ 64) (ha_lt : a < 2 ^ 64) (hne : a ≠ addr) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) a = rdW s a := by
  have hbv_ne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 addr := fun he => by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt haddr_lt] at this
    exact hne this
  dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  rw [haddr]
  simp [hbv_ne]

/-- Memory read after `SD` at the written aligned 8-byte address. -/
theorem rdW_exec_sd_eq {s : State} {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) addr = s.getReg rs2 := by
  dsimp only [execInstrBr, rdW, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  rw [haddr]; simp

end HermiteSVP.Gen

end _mod_Submission_RiscvAsm
