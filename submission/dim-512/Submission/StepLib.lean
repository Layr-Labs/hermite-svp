import Submission.RiscvAsm
import Submission.Fetch

/-!
# Existential RV64IM Single-Step Helpers & Memory Framing

All step helpers hide the successor state behind `∃ s'`, preventing nested
`execInstrBr` term blowup in Lean `4.36.0` and making every subroutine proof
scale linearly in instruction count.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Memory agrees between `s` and `s'` outside `[lo, hi)` (for all 64-bit addresses). -/
def MemOnlyIn (s s' : State) (lo hi : Nat) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → (a < lo ∨ hi ≤ a) → rdW s' a = rdW s a

theorem MemOnlyIn.refl (s : State) (lo hi : Nat) : MemOnlyIn s s lo hi :=
  fun _ _ _ => rfl

theorem MemOnlyIn.of_mem_eq {s s' : State} (h : s'.mem = s.mem) (lo hi : Nat) :
    MemOnlyIn s s' lo hi := fun a _ _ => by simp [rdW, MachineState.getMem, h]

theorem MemOnlyIn.mono {s s' : State} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemOnlyIn s s' lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemOnlyIn s s' lo2 hi2 :=
  fun a ha hdisj => h a ha (by omega)

theorem MemOnlyIn.trans {s0 s1 s2 : State} {lo hi : Nat}
    (h1 : MemOnlyIn s0 s1 lo hi) (h2 : MemOnlyIn s1 s2 lo hi) :
    MemOnlyIn s0 s2 lo hi :=
  fun a ha hdisj => (h2 a ha hdisj).trans (h1 a ha hdisj)

theorem MemOnlyIn.getU_eq {s s' : State} {lo hi ptr L : Nat}
    (h : MemOnlyIn s s' lo hi)
    (hptr : ptr + 8 * L ≤ 2 ^ 64) (hdisj : ptr + 8 * L ≤ lo ∨ hi ≤ ptr) :
    getU s' ptr L = getU s ptr L :=
  getU_congr fun i hi' => h (ptr + 8 * i) (by omega) (by omega)

theorem MemOnlyIn.getS_eq {s s' : State} {lo hi ptr L : Nat}
    (h : MemOnlyIn s s' lo hi) (hptr : ptr + 8 * L ≤ 2 ^ 64)
    (hdisj : ptr + 8 * L ≤ lo ∨ hi ≤ ptr) :
    getS s' ptr L = getS s ptr L :=
  getS_congr fun i hi' => h (ptr + 8 * i) (by omega) (by omega)

theorem MemOnlyIn.rdW_eq {s s' : State} {lo hi a : Nat}
    (h : MemOnlyIn s s' lo hi) (ha : a < 2 ^ 64) (hdisj : a < lo ∨ hi ≤ a) :
    rdW s' a = rdW s a :=
  h a ha hdisj

/-- Readable/writable aligned 8-byte word buffer `[ptr, ptr + 8 * L)`. -/
def BufOk (regions : MemoryRegions) (ptr L : Nat) (w : Bool) : Prop :=
  ptr % 8 = 0 ∧ ptr + 8 * L ≤ MEMORY_BYTES ∧
  ∀ i, i < L → regions.permits image (ptr + 8 * i) 8 w = true

theorem BufOk.word {regions : MemoryRegions} {ptr L i : Nat} {w : Bool}
    (h : BufOk regions ptr L w) (hi : i < L) :
    ptr + 8 * i + 8 ≤ MEMORY_BYTES ∧ (ptr + 8 * i) % 8 = 0 ∧
    regions.permits image (ptr + 8 * i) 8 w = true :=
  ⟨by have := h.2.1; omega, by have := h.1; omega, h.2.2 i hi⟩

theorem BufOk.sub {regions : MemoryRegions} {ptr L off n : Nat} {w : Bool}
    (h : BufOk regions ptr L w) (hn : off + n ≤ L) :
    BufOk regions (ptr + 8 * off) n w :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, fun i hi => by
    have := h.2.2 (off + i) (by omega)
    simpa [Nat.mul_add, Nat.add_assoc] using this⟩

theorem BufOk.lt_pow64 {regions : MemoryRegions} {ptr L : Nat} {w : Bool}
    (h : BufOk regions ptr L w) : ptr + 8 * L ≤ 2 ^ 64 := by
  have := h.2.1; unfold MEMORY_BYTES at this; omega

theorem BufOk.toRead {regions : MemoryRegions} {ptr L : Nat}
    (h : BufOk regions ptr L true) : BufOk regions ptr L false :=
  ⟨h.1, h.2.1, fun i hi => by
    have hp := h.2.2 i hi
    simp only [MemoryRegions.permits, Bool.or_eq_true, Bool.not_true, Bool.false_and,
      Bool.or_false, Bool.not_false, Bool.true_and] at hp ⊢
    exact Or.inl hp⟩

/-- Helper: `BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b)`. -/
theorem bv64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_toNat_eq {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem bv64_add_sext12_nat {a off : Nat} (hoff : off < 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (a + off) := by
  have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 12 off).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    simp only [signExtend12, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hse, ← BitVec.ofNat_add]

theorem sext12_zero : signExtend12 (0 : BitVec 12) = 0#64 := by
  simpa using (bv64_add_sext12_nat (a := 0) (off := 0) (by decide))

theorem sext12_neg1 : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (4095 : BitVec 12).msb = true := by
    rw [BitVec.msb_eq_toNat]; norm_num
  simp only [signExtend12, BitVec.toNat_signExtend, hmsb, ↓reduceIte, BitVec.toNat_setWidth]
  norm_num

theorem sext12_one : signExtend12 (1 : BitVec 12) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have hmsb : (1 : BitVec 12).msb = false := by
    rw [BitVec.msb_eq_toNat]; norm_num
  simp only [signExtend12, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_setWidth]
  decide

theorem pc_add4 (idx : Nat) :
    BitVec.ofNat 64 (4096 + 4 * idx) + 4 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := by
  change BitVec.ofNat 64 (4096 + 4 * idx) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]; congr 1

/-- Helper for positive 13-bit branch offsets (`off < 4096`). -/
theorem pc_branch_fwd {idx off target : Nat} (hoff : off < 4096) (ht : 4096 + 4 * idx + off = 4096 + 4 * target) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : signExtend13 (BitVec.ofNat 13 off) = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 13 off).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hse, ← BitVec.ofNat_add, ht]

/-- Helper for negative 13-bit branch offsets (`2^12 ≤ off < 2^13`). -/
theorem pc_branch_bwd {idx off target : Nat} (hlo : 4096 ≤ off) (hhi : off < 8192)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

/-- Helper for positive 21-bit JAL offsets (`off < 2^20`). -/
theorem pc_jal_fwd {idx off target : Nat} (hoff : off < 1048576) (ht : 4096 + 4 * idx + off = 4096 + 4 * target) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 (BitVec.ofNat 21 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : signExtend21 (BitVec.ofNat 21 off) = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 21 off).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    simp only [signExtend21, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hse, ← BitVec.ofNat_add, ht]

/-- Helper for negative 21-bit JAL offsets (`2^20 ≤ off < 2^21`). -/
theorem pc_jal_bwd {idx off target : Nat} (hlo : 1048576 ≤ off) (hhi : off < 2097152)
    (hidx : 4096 + 4 * idx < 2 ^ 64)
    (ht : 4096 + 4 * target + (2097152 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 (BitVec.ofNat 21 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend21 (BitVec.ofNat 21 off)).toNat = 2 ^ 64 - (2097152 - off) := by
    have hmsb : (BitVec.ofNat 21 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend21, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse]
  omega

/-- Generic `JALR` return to `ra` (when `ra` holds a 4-byte-aligned code address `< 2^64`). -/
theorem pc_ret_val {target : Nat} (ht : 4096 + 4 * target < 2 ^ 64) :
    (BitVec.ofNat 64 (4096 + 4 * target) + signExtend12 (0 : BitVec 12)) &&& (~~~(1#64)) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  rw [sext12_zero, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have h0 : (4096 + 4 * target) % 2 = 0 := by omega
    simp [h0]
  | succ j =>
    have h1 : (1#64).getLsbD (j + 1) = false := by
      simp [BitVec.getLsbD_eq_getElem, show (1#64).toNat = 1 by decide, Nat.testBit_eq_decide_div_mod_eq]
    simp [hi, h1]

/-- Helper: `getReg` after `setReg` at `rd ≠ .x0`. -/
theorem getReg_setReg_eq_ne {s : State} {rd : Reg} {v : BitVec 64} (hrd : rd ≠ .x0) :
    (s.setReg rd v).getReg rd = v :=
  MachineState.getReg_setReg_eq hrd

theorem getReg_setReg_other {s : State} {rd r : Reg} {v : BitVec 64} (hne : r ≠ rd) :
    (s.setReg rd v).getReg r = s.getReg r := by
  cases rd <;> cases r <;> simp_all [MachineState.setReg, MachineState.getReg]

theorem getReg_setPC {s : State} {p : BitVec 64} {r : Reg} :
    (s.setPC p).getReg r = s.getReg r := rfl

theorem mem_setPC {s : State} {p : BitVec 64} :
    (s.setPC p).mem = s.mem := rfl

theorem pc_setPC {s : State} {p : BitVec 64} :
    (s.setPC p).pc = p := rfl

theorem pc_setReg {s : State} {rd : Reg} {v : BitVec 64} :
    (s.setReg rd v).pc = s.pc := by
  cases rd <;> rfl

/-- Generic existential step for any non-memory, non-branch ALU instruction writing `rd ≠ .x0`. -/
theorem step_alu_ex {regions : MemoryRegions} {s : State} {idx : Nat} {instr : Instr}
    {rd : Reg} {val : BitVec 64}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hnomem : memAccess s instr = none)
    (hnotbad : ¬∃ c r, instr = .CSRS c r)
    (hnotctrl : instr ≠ .ECALL ∧ instr ≠ .EBREAK)
    (hnotpseudo : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP)
    (heq : execInstrBr s instr = (s.setReg rd val).setPC (s.pc + 4))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 (instructionCycles (.base instr)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = val ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s instr, step_pure hidx hpc hdec hnomem hnotbad hnotctrl hnotpseudo,
    ?_, ?_, ?_, ?_⟩
  · rw [heq, pc_setPC, hpc, pc_add4]
  · rw [heq, mem_setPC, mem_setReg]
  · rw [heq, getReg_setPC, getReg_setReg_eq_ne hrd]
  · intro r hr; rw [heq, getReg_setPC, getReg_setReg_other hr]

/-- Existential step for `LD rd, off(rs1)`. -/
theorem step_ld_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 false = true)
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = rdW s addr ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.LD rd rs1 off), step_ld hidx hpc hdec haddr hmem halign hperm,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pc_add4]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, haddr]
  · intro r hr; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]

/-- Existential step for `SD rs1, rs2, off`. -/
theorem step_sd_ex {regions : MemoryRegions} {s : State} {idx : Nat}
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hmem : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0)
    (hperm : regions.permits image addr 8 true = true) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      rdW s' addr = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ addr → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hmem; omega
  refine ⟨execInstrBr s (.SD rs1 rs2 off), step_sd hidx hpc hdec haddr hmem halign hperm,
    ?_, rdW_exec_sd_eq haddr, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, pc_add4]
  · intro a ha hne; exact rdW_exec_sd_ne haddr hlt ha hne
  · intro r; dsimp only [execInstrBr]; rfl

/-- Existential step for `JAL x0, off` (unconditional jump). -/
theorem step_j_ex {regions : MemoryRegions} {s : State} {idx target : Nat} {off : BitVec 21}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL .x0 off)))
    (ht : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * target)) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.JAL .x0 off),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, ht]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl

/-- Existential step for `JAL rd, off` (call). -/
theorem step_jal_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {rd : Reg} {off : BitVec 21}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JAL rd off)))
    (ht : BitVec.ofNat 64 (4096 + 4 * idx) + signExtend21 off = BitVec.ofNat 64 (4096 + 4 * target))
    (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.JAL rd off),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hpc, ht]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_eq_ne hrd, hpc, pc_add4]
  · intro r hr; dsimp only [execInstrBr]; rw [getReg_setPC, getReg_setReg_other hr]

/-- Existential step for `JALR x0, rs1, 0` (`ret` when `rs1 = .x1`). -/
theorem step_ret_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * target))
    (ht : 4096 + 4 * target < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.JALR .x0 .x1 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hra, pc_ret_val ht]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl

/-- Existential step for `JALR x0, x5, 0` (indirect return through `x5`). -/
theorem step_jalr_x5_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.JALR .x0 .x5 (0 : BitVec 12))))
    (hrx5 : s.getReg .x5 = BitVec.ofNat 64 (4096 + 4 * target))
    (ht : 4096 + 4 * target < 2 ^ 64) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s (.JALR .x0 .x5 (0 : BitVec 12)),
    step_pure hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩,
    ?_, ?_, ?_⟩
  · dsimp only [execInstrBr]; rw [pc_setPC, hrx5, pc_ret_val ht]
  · dsimp only [execInstrBr]; rw [mem_setPC, mem_setReg]
  · intro r; dsimp only [execInstrBr]; rw [getReg_setPC]; cases r <;> rfl

/-- Generic existential step for any conditional branch (taken or not taken). -/
theorem step_br_ex {regions : MemoryRegions} {s : State} {idx target : Nat}
    {instr : Instr}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base instr))
    (hnomem : memAccess s instr = none)
    (hnotbad : ¬∃ c r, instr = .CSRS c r)
    (hnotctrl : instr ≠ .ECALL ∧ instr ≠ .EBREAK)
    (hnotpseudo : (∀ rd imm, instr ≠ .LI rd imm) ∧ (∀ rd rs, instr ≠ .MV rd rs) ∧ instr ≠ .NOP)
    (hcy : instructionCycles (.base instr) = 1)
    (heq : execInstrBr s instr = s.setPC (BitVec.ofNat 64 (4096 + 4 * target))) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * target) ∧
      s'.mem = s.mem ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  refine ⟨execInstrBr s instr, ?_, ?_, ?_, ?_⟩
  · have h := step_pure (regions := regions) hidx hpc hdec hnomem hnotbad hnotctrl hnotpseudo
    rw [heq, hcy] at h; rw [heq]; exact h
  · rw [heq, pc_setPC]
  · rw [heq, mem_setPC]
  · intro r; rw [heq, getReg_setPC]

/-- Generic `bit` extraction / arithmetic helpers for RV64IM limbs. -/
theorem slli3_eq_mul8 {n : Nat} (hn : n < 2 ^ 61) :
    BitVec.ofNat 64 n <<< (3 : BitVec 6).toNat = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (3 : BitVec 6).toNat = 3 by decide, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_add_u64_toNat_lt {a b : BitVec 64} :
    (a + b).toNat < a.toNat ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt
  omega

theorem bv64_mulhu_eq (a b : BitVec 64) :
    BitVec.extractLsb' 64 64 (a.zeroExtend 128 * b.zeroExtend 128) =
      BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by nlinarith
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod,
      Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

theorem rv64_mulhu_eq (a b : BitVec 64) :
    RiscvZkvm.Rv64.rv64_mulhu a b = BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
  unfold RiscvZkvm.Rv64.rv64_mulhu
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by nlinarith
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]

end HermiteSVP.Gen
