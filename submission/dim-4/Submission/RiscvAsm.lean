import Submission.Input

/-! Reusable RV64IM single-step and composite `GuardedRuns` lemmas for `dim-4`. -/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Doubleword alignment & 64-bit range helper. -/
theorem access_word8 {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (BitVec.ofNat 64 address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (BitVec.ofNat 64 address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

/-- Non-memory ordinary RV64IM instruction step (`ADD`, `SUB`, `ADDI`, `MUL`, `MULHU`, branches, jumps, etc.). -/
theorem GuardedRuns.step_pure {regions : MemoryRegions} {image : Image}
    {s : State} {idx : Nat} {instr : Instr}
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
theorem GuardedRuns.step_ld {regions : MemoryRegions} {image : Image}
    {s : State} {idx : Nat} {rd rs1 : Reg} {off : BitVec 12} {addr : Nat}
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
theorem GuardedRuns.step_sd {regions : MemoryRegions} {image : Image}
    {s : State} {idx : Nat} {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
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

/-- Weakening a `GuardedRuns` cycle count bound to an upper bound `cycles ≤ bound`. -/
def GuardedRunsLe (regions : MemoryRegions) (image : Image) (start finish : State)
    (stepBound cycleBound : Nat) : Prop :=
  ∃ steps cycles, steps ≤ stepBound ∧ cycles ≤ cycleBound ∧
    GuardedRuns regions image start finish steps cycles

theorem GuardedRunsLe.of_exact {regions : MemoryRegions} {image : Image}
    {start finish : State} {steps cycles : Nat}
    (h : GuardedRuns regions image start finish steps cycles) :
    GuardedRunsLe regions image start finish steps cycles :=
  ⟨steps, cycles, le_rfl, le_rfl, h⟩

theorem GuardedRunsLe.mono {regions : MemoryRegions} {image : Image}
    {start finish : State} {s1 s2 c1 c2 : Nat}
    (h : GuardedRunsLe regions image start finish s1 c1)
    (hs : s1 ≤ s2) (hc : c1 ≤ c2) :
    GuardedRunsLe regions image start finish s2 c2 := by
  obtain ⟨s, c, hs', hc', hr⟩ := h
  exact ⟨s, c, hs'.trans hs, hc'.trans hc, hr⟩

theorem GuardedRunsLe.zero (regions : MemoryRegions) (image : Image) (s : State) :
    GuardedRunsLe regions image s s 0 0 :=
  ⟨0, 0, le_rfl, le_rfl, GuardedRuns.zero regions image s⟩

theorem GuardedRunsLe.thenDo {regions : MemoryRegions} {image : Image}
    {s1 s2 s3 : State} {st1 c1 st2 c2 : Nat}
    (h1 : GuardedRunsLe regions image s1 s2 st1 c1)
    (h2 : GuardedRunsLe regions image s2 s3 st2 c2) :
    GuardedRunsLe regions image s1 s3 (st1 + st2) (c1 + c2) := by
  obtain ⟨a, b, ha, hb, hr1⟩ := h1
  obtain ⟨c, d, hc, hd, hr2⟩ := h2
  exact ⟨a + c, b + d, Nat.add_le_add ha hc, Nat.add_le_add hb hd, hr1.thenDo hr2⟩

theorem GuardedRunsLe.halt_success {regions : MemoryRegions} {image : Image}
    {start finish : State} {stBound cBound W : Nat}
    (h : GuardedRunsLe regions image start finish stBound cBound)
    (hfuel : stBound + 1 ≤ W)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0) :
    let res := execute image W start (some regions)
    res.exit = .success ∧ res.state = finish ∧ res.cycles ≤ cBound + 1 := by
  obtain ⟨st, cy, hst, hcy, hrun⟩ := h
  have hrew : W = st + ((W - (st + 1)) + 1) := by omega
  dsimp only
  rw [hrew, hrun.halt_success fetched halt status (W - (st + 1))]
  exact ⟨rfl, rfl, by dsimp; omega⟩

end HermiteSVP.Dim4
