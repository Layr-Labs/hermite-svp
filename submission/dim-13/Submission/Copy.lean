import Submission.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- One straight-line image for every admitted dimension `k ≤ 13`.  A `24`-instruction
dispatch chain tests `k = 13, 12, …, 2` in that order and falls through to the `k = 1`
block; block `K k` issues all `k` loads into `x17…x29` before any store, so no store can
disturb a later load.  Every path costs exactly `31` cycles (the `k = 1` path costs `29`). -/
def image : Image := ⟨[
  0xff360093,
  0x34008e63,
  0xff460093,
  0x2e008463,
  0xff560093,
  0x26008e63,
  0xff660093,
  0x20008c63,
  0xff760093,
  0x1a008e63,
  0xff860093,
  0x16008463,
  0xff960093,
  0x10008e63,
  0xffa60093,
  0x0c008c63,
  0xffb60093,
  0x08008e63,
  0xffc60093,
  0x06008463,
  0xffd60093,
  0x02008e63,
  0xffe60093,
  0x00008c63,
  0x00853883,
  0x0115b023,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x01853903,
  0x0115b023,
  0x0125b423,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x02053903,
  0x03853983,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x02853903,
  0x04853983,
  0x06853a03,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x03053903,
  0x05853983,
  0x08053a03,
  0x0a853a83,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x03853903,
  0x06853983,
  0x09853a03,
  0x0c853a83,
  0x0f853b03,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x04053903,
  0x07853983,
  0x0b053a03,
  0x0e853a83,
  0x12053b03,
  0x15853b83,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x04853903,
  0x08853983,
  0x0c853a03,
  0x10853a83,
  0x14853b03,
  0x18853b83,
  0x1c853c03,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x0385bc23,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x05053903,
  0x09853983,
  0x0e053a03,
  0x12853a83,
  0x17053b03,
  0x1b853b83,
  0x20053c03,
  0x24853c83,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x0385bc23,
  0x0595b023,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x05853903,
  0x0a853983,
  0x0f853a03,
  0x14853a83,
  0x19853b03,
  0x1e853b83,
  0x23853c03,
  0x28853c83,
  0x2d853d03,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x0385bc23,
  0x0595b023,
  0x05a5b423,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x06053903,
  0x0b853983,
  0x11053a03,
  0x16853a83,
  0x1c053b03,
  0x21853b83,
  0x27053c03,
  0x2c853c83,
  0x32053d03,
  0x37853d83,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x0385bc23,
  0x0595b023,
  0x05a5b423,
  0x05b5b823,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x06853903,
  0x0c853983,
  0x12853a03,
  0x18853a83,
  0x1e853b03,
  0x24853b83,
  0x2a853c03,
  0x30853c83,
  0x36853d03,
  0x3c853d83,
  0x42853e03,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x0385bc23,
  0x0595b023,
  0x05a5b423,
  0x05b5b823,
  0x05c5bc23,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00853883,
  0x07053903,
  0x0d853983,
  0x14053a03,
  0x1a853a83,
  0x21053b03,
  0x27853b83,
  0x2e053c03,
  0x34853c83,
  0x3b053d03,
  0x41853d83,
  0x48053e03,
  0x4e853e83,
  0x0115b023,
  0x0125b423,
  0x0135b823,
  0x0145bc23,
  0x0355b023,
  0x0365b423,
  0x0375b823,
  0x0385bc23,
  0x0595b023,
  0x05a5b423,
  0x05b5b823,
  0x05c5bc23,
  0x07d5b023,
  0x00100293,
  0x00000513,
  0x00000073
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (dims : n ≤ 13) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 13) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 3780691 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 3780691 1 = 1 := by interval_cases p <;> decide
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3780691 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem source_access {n r : Nat} (dims : n ≤ 13) (hr : r < n) :
    accessValid (word (source n r)) 8 = true := by
  obtain ⟨h1, h2⟩ := address_bounds dims hr hr
  exact access_word (by omega) (source_aligned n r)

private theorem dest_access {n r : Nat} (dims : n ≤ 13) (hr : r < n) :
    accessValid (word (destination n r)) 8 = true :=
  access_word (address_bounds dims hr hr).2 (destination_aligned n r)

private theorem dest_ne {n i j : Nat} (dims : n ≤ 13) (hi : i < n) (hj : j < n) (h : i ≠ j) :
    word (destination n i) ≠ word (destination n j) := by
  obtain ⟨_, b1⟩ := address_bounds dims hi hi
  obtain ⟨_, b2⟩ := address_bounds dims hj hj
  unfold MEMORY_BYTES at b1 b2
  exact encoded_ne (by omega) (by omega) (by unfold destination; omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem pc_add4 {a b : Nat} (h : a + 4 = b) : word a + 4 = word b := by
  show BitVec.ofNat 64 a + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add, h]

/-! ### `setReg` bookkeeping for a symbolic destination register.

`MachineState.setReg` matches on its register argument, so none of these reduce by `rfl`
when the destination is a variable.  Exposing the *fields* (`regs`, `mem`) rather than
`getReg` keeps every call-site fact `O(1)`: `getReg` on a concrete register is definitionally
`regs` on that register, while a generic `∀ r' ≠ rd, f.getReg r' = s.getReg r'` is not
provable at all (it is false at `r' = .x0` only vacuously, and `getReg` will not reduce for a
variable). -/

private theorem setReg_regs_self (s : State) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).regs r = v := by
  cases r <;> simp_all [MachineState.setReg]

private theorem setReg_regs_other (s : State) (r r' : Reg) (v : Word) (h : r ≠ .x0)
    (h' : r' ≠ r) : (s.setReg r v).regs r' = s.regs r' := by
  cases r <;> simp_all [MachineState.setReg]

private theorem setReg_mem (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

/-! ### Branch bookkeeping -/

private theorem beq_taken (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (h : s.getReg r1 = s.getReg r2) :
    (execInstrBr s (.BEQ r1 r2 off)).pc = s.pc + signExtend13 off := by
  simp [execInstrBr, h, MachineState.setPC]

private theorem beq_fall (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (h : s.getReg r1 ≠ s.getReg r2) :
    (execInstrBr s (.BEQ r1 r2 off)).pc = s.pc + 4 := by
  simp [execInstrBr, h, MachineState.setPC]

private theorem beq_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl

private theorem beq_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ r1 r2 off)).getMem a = s.getMem a := by
  simp only [execInstrBr]; split <;> rfl

/-! ### One checked dispatch test: `ADDI x1,x12,-j` then `BEQ x1,x0,off` -/

private theorem dispatch_taken {s : State} (regions : MemoryRegions) {k : Nat}
    (imm : BitVec 12) (off : BitVec 13) (idx target : Nat) (hidx : idx + 1 < 2 ^ 40)
    (pcEq : s.pc = word (4096 + 4 * idx))
    (cnt : s.getReg .x12 = word k)
    (hzero : word k + signExtend12 imm = (0 : Word))
    (htgt : word (4096 + 4 * (idx + 1)) + signExtend13 off = word (4096 + 4 * target))
    (dec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x1 .x12 imm)))
    (dec1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.BEQ .x1 .x0 off))) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = word (4096 + 4 * target)
      ∧ f.getReg .x10 = s.getReg .x10 ∧ f.getReg .x11 = s.getReg .x11
      ∧ f.getReg .x12 = s.getReg .x12 ∧ ∀ a, f.getMem a = s.getMem a := by
  have step0 : GuardedRuns regions image s (execInstrBr s (.ADDI .x1 .x12 imm)) 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code image s idx (.base (.ADDI .x1 .x12 imm)) (by omega) pcEq dec0) rfl rfl
  have pc1 : (execInstrBr s (.ADDI .x1 .x12 imm)).pc = word (4096 + 4 * (idx + 1)) := by
    show s.pc + 4 = _
    rw [pcEq]; exact pc_add4 (by omega)
  have zero : (execInstrBr s (.ADDI .x1 .x12 imm)).getReg .x1
      = (execInstrBr s (.ADDI .x1 .x12 imm)).getReg .x0 := by
    show s.getReg .x12 + signExtend12 imm = (0 : Word)
    rw [cnt]; exact hzero
  have step1 : GuardedRuns regions image (execInstrBr s (.ADDI .x1 .x12 imm))
      (execInstrBr (execInstrBr s (.ADDI .x1 .x12 imm)) (.BEQ .x1 .x0 off)) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image _ (idx + 1) (.base (.BEQ .x1 .x0 off))
      (by omega) pc1 dec1) rfl rfl
  refine ⟨_, step0.thenDo step1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [beq_taken _ _ _ _ zero, pc1]; exact htgt
  · rw [beq_reg]; rfl
  · rw [beq_reg]; rfl
  · rw [beq_reg]; rfl
  · intro a; rw [beq_mem]; rfl

private theorem dispatch_fall {s : State} (regions : MemoryRegions) {k : Nat}
    (imm : BitVec 12) (off : BitVec 13) (idx : Nat) (hidx : idx + 1 < 2 ^ 40)
    (pcEq : s.pc = word (4096 + 4 * idx))
    (cnt : s.getReg .x12 = word k)
    (hnz : word k + signExtend12 imm ≠ (0 : Word))
    (dec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x1 .x12 imm)))
    (dec1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.BEQ .x1 .x0 off))) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = word (4096 + 4 * (idx + 2))
      ∧ f.getReg .x10 = s.getReg .x10 ∧ f.getReg .x11 = s.getReg .x11
      ∧ f.getReg .x12 = s.getReg .x12 ∧ ∀ a, f.getMem a = s.getMem a := by
  have step0 : GuardedRuns regions image s (execInstrBr s (.ADDI .x1 .x12 imm)) 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code image s idx (.base (.ADDI .x1 .x12 imm)) (by omega) pcEq dec0) rfl rfl
  have pc1 : (execInstrBr s (.ADDI .x1 .x12 imm)).pc = word (4096 + 4 * (idx + 1)) := by
    show s.pc + 4 = _
    rw [pcEq]; exact pc_add4 (by omega)
  have nz : (execInstrBr s (.ADDI .x1 .x12 imm)).getReg .x1
      ≠ (execInstrBr s (.ADDI .x1 .x12 imm)).getReg .x0 := by
    show s.getReg .x12 + signExtend12 imm ≠ (0 : Word)
    rw [cnt]; exact hnz
  have step1 : GuardedRuns regions image (execInstrBr s (.ADDI .x1 .x12 imm))
      (execInstrBr (execInstrBr s (.ADDI .x1 .x12 imm)) (.BEQ .x1 .x0 off)) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image _ (idx + 1) (.base (.BEQ .x1 .x0 off))
      (by omega) pc1 dec1) rfl rfl
  refine ⟨_, step0.thenDo step1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [beq_fall _ _ _ _ nz, pc1]
    exact pc_add4 (show 4096 + 4 * (idx + 1) + 4 = 4096 + 4 * (idx + 2) by omega)
  · rw [beq_reg]; rfl
  · rw [beq_reg]; rfl
  · rw [beq_reg]; rfl
  · intro a; rw [beq_mem]; rfl

/-! ### One checked load and one checked store, in opaque-successor (`∃ f`) form -/

private theorem load_step {s : State} {regions : MemoryRegions} (n r : Nat) (rd : Reg)
    (hrd : rd ≠ .x0) (off : BitVec 12) (idx : Nat) (hidx : idx < 2 ^ 40)
    (dims : n ≤ 13) (hr : r < n) (access : CopyAccess n regions)
    (sr : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (hoff : word DIMENSION_INPUT_BASE + signExtend12 off = word (source n r))
    (pcEq : s.pc = word (4096 + 4 * idx))
    (dec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd .x10 off))) :
    ∃ f : State, GuardedRuns regions image s f 1 1
      ∧ f.pc = word (4096 + 4 * (idx + 1))
      ∧ f.regs rd = s.getMem (word (source n r))
      ∧ (∀ r' : Reg, r' ≠ rd → f.regs r' = s.regs r')
      ∧ (∀ a : Word, f.getMem a = s.getMem a) := by
  have addr : s.getReg .x10 + signExtend12 off = word (source n r) := by rw [sr]; exact hoff
  have step : GuardedRuns regions image s (execInstrBr s (.LD rd .x10 off)) 1 1 := by
    refine GuardedRuns.ordinary
      (fetch_of_code image s idx (.base (.LD rd .x10 off)) hidx pcEq dec) ?_ ?_
    · show regions.permits image (s.getReg .x10 + signExtend12 off).toNat 8 false = true
      rw [addr]; exact access.load r hr
    · show (if accessValid (s.getReg .x10 + signExtend12 off) 8 then
        some (execInstrBr s (.LD rd .x10 off)) else none) = _
      rw [addr, source_access dims hr]
      rfl
  refine ⟨_, step, ?_, ?_, ?_, ?_⟩
  · show s.pc + 4 = _
    rw [pcEq]; exact pc_add4 (by omega)
  · show (s.setReg rd (s.getMem (s.getReg .x10 + signExtend12 off))).regs rd = _
    rw [setReg_regs_self s rd _ hrd, addr]
  · intro r' hne
    show (s.setReg rd (s.getMem (s.getReg .x10 + signExtend12 off))).regs r' = _
    exact setReg_regs_other s rd r' _ hrd hne
  · intro a
    show (s.setReg rd (s.getMem (s.getReg .x10 + signExtend12 off))).mem a = _
    rw [setReg_mem]
    rfl

private theorem store_step {s : State} {regions : MemoryRegions} (n r : Nat) (rs : Reg)
    (off : BitVec 12) (idx : Nat) (hidx : idx < 2 ^ 40)
    (dims : n ≤ 13) (hr : r < n) (access : CopyAccess n regions)
    (dr : s.getReg .x11 = word (destination n 0))
    (hoff : word (destination n 0) + signExtend12 off = word (destination n r))
    (pcEq : s.pc = word (4096 + 4 * idx))
    (dec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD .x11 rs off))) :
    ∃ f : State, GuardedRuns regions image s f 1 1
      ∧ f.pc = word (4096 + 4 * (idx + 1))
      ∧ f.regs = s.regs
      ∧ (∀ a : Word, f.getMem a
          = if a = word (destination n r) then s.getReg rs else s.getMem a) := by
  have addr : s.getReg .x11 + signExtend12 off = word (destination n r) := by rw [dr]; exact hoff
  have step : GuardedRuns regions image s (execInstrBr s (.SD .x11 rs off)) 1 1 := by
    refine GuardedRuns.ordinary
      (fetch_of_code image s idx (.base (.SD .x11 rs off)) hidx pcEq dec) ?_ ?_
    · show regions.permits image (s.getReg .x11 + signExtend12 off).toNat 8 true = true
      rw [addr]; exact access.store r hr
    · show (if accessValid (s.getReg .x11 + signExtend12 off) 8 then
        some (execInstrBr s (.SD .x11 rs off)) else none) = _
      rw [addr, dest_access dims hr]
      rfl
  refine ⟨_, step, ?_, rfl, ?_⟩
  · show s.pc + 4 = _
    rw [pcEq]; exact pc_add4 (by omega)
  · intro a
    show (s.setMem (s.getReg .x11 + signExtend12 off) (s.getReg rs)).getMem a = _
    rw [readMem_writeMem, addr]

/-! ### Closing a block: `ADDI x5,x0,1 ; ADDI x10,x0,0 ; ECALL` -/

private theorem tail_step {s : State} (regions : MemoryRegions) (idx : Nat)
    (hidx : idx + 2 < 2 ^ 40)
    (pcEq : s.pc = word (4096 + 4 * idx))
    (dec0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)))
    (dec1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)))
    (dec2 : (image.code[idx+2]?).bind decodeInstruction = some (.base .ECALL)) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ fetch image f = some (.base .ECALL)
      ∧ f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧ ∀ a, f.getMem a = s.getMem a := by
  have step0 : GuardedRuns regions image s (execInstrBr s (.ADDI .x5 .x0 1)) 1 1 :=
    GuardedRuns.ordinary
      (fetch_of_code image s idx (.base (.ADDI .x5 .x0 1)) (by omega) pcEq dec0) rfl rfl
  have pc1 : (execInstrBr s (.ADDI .x5 .x0 1)).pc = word (4096 + 4 * (idx + 1)) := by
    show s.pc + 4 = _
    rw [pcEq]; exact pc_add4 (by omega)
  have step1 : GuardedRuns regions image (execInstrBr s (.ADDI .x5 .x0 1))
      (execInstrBr (execInstrBr s (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image _ (idx + 1) (.base (.ADDI .x10 .x0 0))
      (by omega) pc1 dec1) rfl rfl
  have pc2 : (execInstrBr (execInstrBr s (.ADDI .x5 .x0 1)) (.ADDI .x10 .x0 0)).pc
      = word (4096 + 4 * (idx + 2)) := by
    show (execInstrBr s (.ADDI .x5 .x0 1)).pc + 4 = _
    rw [pc1]
    exact pc_add4 (show 4096 + 4 * (idx + 1) + 4 = 4096 + 4 * (idx + 2) by omega)
  exact ⟨_, step0.thenDo step1,
    fetch_of_code image _ (idx + 2) (.base .ECALL) (by omega) pc2 dec2, rfl, rfl, fun _ => rfl⟩



/-! ### Turning a finished block into the scored statement -/

private theorem finish {p n W steps bound : Nat} (basis : Basis n) (pos : 0 < n)
    (hn : n ≤ p) (hp : p ≤ 13) (S : Nat) (f : State)
    (runs : GuardedRuns (dimensionRegions p n image S 3780691 1) image
      (riscvDimensionInitial p image basis S 3780691 1) f steps steps)
    (ecall : fetch image f = some (.base .ECALL))
    (h5 : f.getReg .x5 = 1) (h10 : f.getReg .x10 = 0)
    (outs : ∀ i : Fin n, f.getMem (word (destination n i.val))
      = BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (input : RiscvDimensionInput p basis)
    (hb : steps + 1 ≤ bound) (hw : bound ≤ W) :
    let result := execute image W (riscvDimensionInitial p image basis S 3780691 1)
      (some (dimensionRegions p n image S 3780691 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3780691 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ bound := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 3780691 1 = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have halted := runs.halt_success ecall h5 h10 (W - (steps + 1))
  dsimp only
  rw [show W = steps + ((W - (steps + 1)) + 1) by omega, halted]
  refine ⟨rfl, ?_, by dsimp only; omega⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  refine (congrArg BitVec.toInt (outs i)).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have hbits : riscvDimensionEntryBits p ≤ 20 := by interval_cases p <;> decide
  have hmono : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 20 :=
    Nat.pow_le_pow_right (by norm_num) hbits
  have hb2 : (2 : Nat) ^ 20 = 1048576 := by norm_num
  have ebd : (basis i ⟨0, pos⟩).natAbs < 1048576 := by omega
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega


/-- One straight-line image and one budget cover every admitted dimension. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hp : p ≤ 13) (S : Nat) (enough : 31 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3780691 1)
      (some (dimensionRegions p n image S 3780691 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3780691 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 31 := by
  have hnN : n ≤ 13 := le_trans hn hp
  interval_cases n
  -- dimension k = 1: dispatch, then block K1 at image index 24
  · have dims : 1 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 1 = destination 1 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 1 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 1 := rfl
    have in0 : ∀ i, (h : i < 1) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 1 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 1 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 1) → e1.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 1 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 1 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 1) → e2.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 1 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 1 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 1) → e3.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 1 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 1 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 1) → e4.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 1 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 1 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 1) → e5.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 1 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 1 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 1) → e6.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-7) 284 12 (by omega) PC6 cnt_e6 (by decide) rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 1 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 1 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 1) → e7.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨e8, R8, PC8, A8, B8, C8, M8⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-6) 216 14 (by omega) PC7 cnt_e7 (by decide) rfl rfl
    have sr_e8 : e8.getReg .x10 = word DIMENSION_INPUT_BASE := A8.trans sr_e7
    have dr_e8 : e8.getReg .x11 = word (destination 1 0) := B8.trans dr_e7
    have cnt_e8 : e8.getReg .x12 = word 1 := C8.trans cnt_e7
    have in_e8 : ∀ i, (h : i < 1) → e8.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M8 _).trans (in_e7 i h)
    obtain ⟨e9, R9, PC9, A9, B9, C9, M9⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-5) 156 16 (by omega) PC8 cnt_e8 (by decide) rfl rfl
    have sr_e9 : e9.getReg .x10 = word DIMENSION_INPUT_BASE := A9.trans sr_e8
    have dr_e9 : e9.getReg .x11 = word (destination 1 0) := B9.trans dr_e8
    have cnt_e9 : e9.getReg .x12 = word 1 := C9.trans cnt_e8
    have in_e9 : ∀ i, (h : i < 1) → e9.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M9 _).trans (in_e8 i h)
    obtain ⟨e10, R10, PC10, A10, B10, C10, M10⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-4) 104 18 (by omega) PC9 cnt_e9 (by decide) rfl rfl
    have sr_e10 : e10.getReg .x10 = word DIMENSION_INPUT_BASE := A10.trans sr_e9
    have dr_e10 : e10.getReg .x11 = word (destination 1 0) := B10.trans dr_e9
    have cnt_e10 : e10.getReg .x12 = word 1 := C10.trans cnt_e9
    have in_e10 : ∀ i, (h : i < 1) → e10.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M10 _).trans (in_e9 i h)
    obtain ⟨e11, R11, PC11, A11, B11, C11, M11⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-3) 60 20 (by omega) PC10 cnt_e10 (by decide) rfl rfl
    have sr_e11 : e11.getReg .x10 = word DIMENSION_INPUT_BASE := A11.trans sr_e10
    have dr_e11 : e11.getReg .x11 = word (destination 1 0) := B11.trans dr_e10
    have cnt_e11 : e11.getReg .x12 = word 1 := C11.trans cnt_e10
    have in_e11 : ∀ i, (h : i < 1) → e11.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M11 _).trans (in_e10 i h)
    obtain ⟨e12, R12, PC12, A12, B12, C12, M12⟩ :=
      dispatch_fall (dimensionRegions p 1 image S 3780691 1) (-2) 24 22 (by omega) PC11 cnt_e11 (by decide) rfl rfl
    have sr_e12 : e12.getReg .x10 = word DIMENSION_INPUT_BASE := A12.trans sr_e11
    have dr_e12 : e12.getReg .x11 = word (destination 1 0) := B12.trans dr_e11
    have cnt_e12 : e12.getReg .x12 = word 1 := C12.trans cnt_e11
    have in_e12 : ∀ i, (h : i < 1) → e12.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M12 _).trans (in_e11 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 1 0 .x17 (by decide) 8 24 (by omega) dims (by omega) access sr_e12 rfl PC12 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 25) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e12
    have DRL0 : ld0.getReg .x11 = word (destination 1 0) := (KR0 .x11 (by decide)).trans dr_e12
    have INL0 : ∀ i, (h : i < 1) → ld0.getMem (word (source 1 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e12 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e12 0 (by omega))
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 1 0 .x17 0 25 (by omega) dims (by omega) access DRL0 rfl PCL0 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 26) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 1 0) := (congrFun GR0 .x11).trans DRL0
    have O0x0 : st0.getMem (word (destination 1 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL0x0
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 1 image S 3780691 1) 26 (by omega) PCS0 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 1 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O0x0
    have outs : ∀ i : Fin 1, gfin.getMem (word (destination 1 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
    exact finish basis pos hn hp S gfin (((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo R8).thenDo R9).thenDo R10).thenDo R11).thenDo R12).thenDo L0).thenDo S0).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 2: dispatch, then block K2 at image index 29
  · have dims : 2 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 2 = destination 2 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 2 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 2 := rfl
    have in0 : ∀ i, (h : i < 2) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 2 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 2 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 2) → e1.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 2 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 2 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 2) → e2.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 2 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 2 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 2) → e3.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 2 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 2 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 2) → e4.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 2 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 2 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 2) → e5.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 2 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 2 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 2) → e6.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-7) 284 12 (by omega) PC6 cnt_e6 (by decide) rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 2 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 2 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 2) → e7.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨e8, R8, PC8, A8, B8, C8, M8⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-6) 216 14 (by omega) PC7 cnt_e7 (by decide) rfl rfl
    have sr_e8 : e8.getReg .x10 = word DIMENSION_INPUT_BASE := A8.trans sr_e7
    have dr_e8 : e8.getReg .x11 = word (destination 2 0) := B8.trans dr_e7
    have cnt_e8 : e8.getReg .x12 = word 2 := C8.trans cnt_e7
    have in_e8 : ∀ i, (h : i < 2) → e8.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M8 _).trans (in_e7 i h)
    obtain ⟨e9, R9, PC9, A9, B9, C9, M9⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-5) 156 16 (by omega) PC8 cnt_e8 (by decide) rfl rfl
    have sr_e9 : e9.getReg .x10 = word DIMENSION_INPUT_BASE := A9.trans sr_e8
    have dr_e9 : e9.getReg .x11 = word (destination 2 0) := B9.trans dr_e8
    have cnt_e9 : e9.getReg .x12 = word 2 := C9.trans cnt_e8
    have in_e9 : ∀ i, (h : i < 2) → e9.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M9 _).trans (in_e8 i h)
    obtain ⟨e10, R10, PC10, A10, B10, C10, M10⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-4) 104 18 (by omega) PC9 cnt_e9 (by decide) rfl rfl
    have sr_e10 : e10.getReg .x10 = word DIMENSION_INPUT_BASE := A10.trans sr_e9
    have dr_e10 : e10.getReg .x11 = word (destination 2 0) := B10.trans dr_e9
    have cnt_e10 : e10.getReg .x12 = word 2 := C10.trans cnt_e9
    have in_e10 : ∀ i, (h : i < 2) → e10.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M10 _).trans (in_e9 i h)
    obtain ⟨e11, R11, PC11, A11, B11, C11, M11⟩ :=
      dispatch_fall (dimensionRegions p 2 image S 3780691 1) (-3) 60 20 (by omega) PC10 cnt_e10 (by decide) rfl rfl
    have sr_e11 : e11.getReg .x10 = word DIMENSION_INPUT_BASE := A11.trans sr_e10
    have dr_e11 : e11.getReg .x11 = word (destination 2 0) := B11.trans dr_e10
    have cnt_e11 : e11.getReg .x12 = word 2 := C11.trans cnt_e10
    have in_e11 : ∀ i, (h : i < 2) → e11.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M11 _).trans (in_e10 i h)
    obtain ⟨e12, R12, PC12, A12, B12, C12, M12⟩ :=
      dispatch_taken (dimensionRegions p 2 image S 3780691 1) (-2) 24 22 29 (by omega) PC11 cnt_e11 rfl rfl rfl rfl
    have sr_e12 : e12.getReg .x10 = word DIMENSION_INPUT_BASE := A12.trans sr_e11
    have dr_e12 : e12.getReg .x11 = word (destination 2 0) := B12.trans dr_e11
    have cnt_e12 : e12.getReg .x12 = word 2 := C12.trans cnt_e11
    have in_e12 : ∀ i, (h : i < 2) → e12.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M12 _).trans (in_e11 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 2 0 .x17 (by decide) 8 29 (by omega) dims (by omega) access sr_e12 rfl PC12 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 30) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e12
    have DRL0 : ld0.getReg .x11 = word (destination 2 0) := (KR0 .x11 (by decide)).trans dr_e12
    have INL0 : ∀ i, (h : i < 2) → ld0.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e12 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e12 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 2 1 .x18 (by decide) 24 30 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 31) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 2 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 2) → ld1.getMem (word (source 2 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 2 0 .x17 0 31 (by omega) dims (by omega) access DRL1 rfl PCL1 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 32) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 2 0) := (congrFun GR0 .x11).trans DRL1
    have O0x0 : st0.getMem (word (destination 2 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL1x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL1x1
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 2 1 .x18 8 32 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 33) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 2 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 2 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 2 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 2 image S 3780691 1) 33 (by omega) PCS1 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 2 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O1x0
    have OUT1 : gfin.getMem (word (destination 2 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O1x1
    have outs : ∀ i : Fin 2, gfin.getMem (word (destination 2 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
    exact finish basis pos hn hp S gfin (((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo R8).thenDo R9).thenDo R10).thenDo R11).thenDo R12).thenDo L0).thenDo L1).thenDo S0).thenDo S1).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 3: dispatch, then block K3 at image index 36
  · have dims : 3 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 3 = destination 3 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 3 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 3 := rfl
    have in0 : ∀ i, (h : i < 3) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 3 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 3 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 3) → e1.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 3 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 3 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 3) → e2.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 3 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 3 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 3) → e3.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 3 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 3 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 3) → e4.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 3 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 3 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 3) → e5.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 3 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 3 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 3) → e6.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-7) 284 12 (by omega) PC6 cnt_e6 (by decide) rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 3 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 3 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 3) → e7.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨e8, R8, PC8, A8, B8, C8, M8⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-6) 216 14 (by omega) PC7 cnt_e7 (by decide) rfl rfl
    have sr_e8 : e8.getReg .x10 = word DIMENSION_INPUT_BASE := A8.trans sr_e7
    have dr_e8 : e8.getReg .x11 = word (destination 3 0) := B8.trans dr_e7
    have cnt_e8 : e8.getReg .x12 = word 3 := C8.trans cnt_e7
    have in_e8 : ∀ i, (h : i < 3) → e8.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M8 _).trans (in_e7 i h)
    obtain ⟨e9, R9, PC9, A9, B9, C9, M9⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-5) 156 16 (by omega) PC8 cnt_e8 (by decide) rfl rfl
    have sr_e9 : e9.getReg .x10 = word DIMENSION_INPUT_BASE := A9.trans sr_e8
    have dr_e9 : e9.getReg .x11 = word (destination 3 0) := B9.trans dr_e8
    have cnt_e9 : e9.getReg .x12 = word 3 := C9.trans cnt_e8
    have in_e9 : ∀ i, (h : i < 3) → e9.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M9 _).trans (in_e8 i h)
    obtain ⟨e10, R10, PC10, A10, B10, C10, M10⟩ :=
      dispatch_fall (dimensionRegions p 3 image S 3780691 1) (-4) 104 18 (by omega) PC9 cnt_e9 (by decide) rfl rfl
    have sr_e10 : e10.getReg .x10 = word DIMENSION_INPUT_BASE := A10.trans sr_e9
    have dr_e10 : e10.getReg .x11 = word (destination 3 0) := B10.trans dr_e9
    have cnt_e10 : e10.getReg .x12 = word 3 := C10.trans cnt_e9
    have in_e10 : ∀ i, (h : i < 3) → e10.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M10 _).trans (in_e9 i h)
    obtain ⟨e11, R11, PC11, A11, B11, C11, M11⟩ :=
      dispatch_taken (dimensionRegions p 3 image S 3780691 1) (-3) 60 20 36 (by omega) PC10 cnt_e10 rfl rfl rfl rfl
    have sr_e11 : e11.getReg .x10 = word DIMENSION_INPUT_BASE := A11.trans sr_e10
    have dr_e11 : e11.getReg .x11 = word (destination 3 0) := B11.trans dr_e10
    have cnt_e11 : e11.getReg .x12 = word 3 := C11.trans cnt_e10
    have in_e11 : ∀ i, (h : i < 3) → e11.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M11 _).trans (in_e10 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 3 0 .x17 (by decide) 8 36 (by omega) dims (by omega) access sr_e11 rfl PC11 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 37) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e11
    have DRL0 : ld0.getReg .x11 = word (destination 3 0) := (KR0 .x11 (by decide)).trans dr_e11
    have INL0 : ∀ i, (h : i < 3) → ld0.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e11 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e11 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 3 1 .x18 (by decide) 32 37 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 38) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 3 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 3) → ld1.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 3 2 .x19 (by decide) 56 38 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 39) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 3 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 3) → ld2.getMem (word (source 3 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 3 0 .x17 0 39 (by omega) dims (by omega) access DRL2 rfl PCL2 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 40) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 3 0) := (congrFun GR0 .x11).trans DRL2
    have O0x0 : st0.getMem (word (destination 3 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL2x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL2x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL2x2
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 3 1 .x18 8 40 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 41) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 3 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 3 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 3 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 3 2 .x19 16 41 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 42) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 3 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 3 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 3 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 3 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 3 image S 3780691 1) 42 (by omega) PCS2 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 3 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O2x0
    have OUT1 : gfin.getMem (word (destination 3 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O2x1
    have OUT2 : gfin.getMem (word (destination 3 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O2x2
    have outs : ∀ i : Fin 3, gfin.getMem (word (destination 3 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
    exact finish basis pos hn hp S gfin ((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo R8).thenDo R9).thenDo R10).thenDo R11).thenDo L0).thenDo L1).thenDo L2).thenDo S0).thenDo S1).thenDo S2).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 4: dispatch, then block K4 at image index 45
  · have dims : 4 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 4 = destination 4 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 4 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 4 := rfl
    have in0 : ∀ i, (h : i < 4) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 4 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 4 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 4) → e1.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 4 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 4 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 4) → e2.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 4 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 4 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 4) → e3.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 4 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 4 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 4) → e4.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 4 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 4 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 4) → e5.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 4 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 4 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 4) → e6.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-7) 284 12 (by omega) PC6 cnt_e6 (by decide) rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 4 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 4 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 4) → e7.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨e8, R8, PC8, A8, B8, C8, M8⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-6) 216 14 (by omega) PC7 cnt_e7 (by decide) rfl rfl
    have sr_e8 : e8.getReg .x10 = word DIMENSION_INPUT_BASE := A8.trans sr_e7
    have dr_e8 : e8.getReg .x11 = word (destination 4 0) := B8.trans dr_e7
    have cnt_e8 : e8.getReg .x12 = word 4 := C8.trans cnt_e7
    have in_e8 : ∀ i, (h : i < 4) → e8.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M8 _).trans (in_e7 i h)
    obtain ⟨e9, R9, PC9, A9, B9, C9, M9⟩ :=
      dispatch_fall (dimensionRegions p 4 image S 3780691 1) (-5) 156 16 (by omega) PC8 cnt_e8 (by decide) rfl rfl
    have sr_e9 : e9.getReg .x10 = word DIMENSION_INPUT_BASE := A9.trans sr_e8
    have dr_e9 : e9.getReg .x11 = word (destination 4 0) := B9.trans dr_e8
    have cnt_e9 : e9.getReg .x12 = word 4 := C9.trans cnt_e8
    have in_e9 : ∀ i, (h : i < 4) → e9.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M9 _).trans (in_e8 i h)
    obtain ⟨e10, R10, PC10, A10, B10, C10, M10⟩ :=
      dispatch_taken (dimensionRegions p 4 image S 3780691 1) (-4) 104 18 45 (by omega) PC9 cnt_e9 rfl rfl rfl rfl
    have sr_e10 : e10.getReg .x10 = word DIMENSION_INPUT_BASE := A10.trans sr_e9
    have dr_e10 : e10.getReg .x11 = word (destination 4 0) := B10.trans dr_e9
    have cnt_e10 : e10.getReg .x12 = word 4 := C10.trans cnt_e9
    have in_e10 : ∀ i, (h : i < 4) → e10.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M10 _).trans (in_e9 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 4 0 .x17 (by decide) 8 45 (by omega) dims (by omega) access sr_e10 rfl PC10 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 46) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e10
    have DRL0 : ld0.getReg .x11 = word (destination 4 0) := (KR0 .x11 (by decide)).trans dr_e10
    have INL0 : ∀ i, (h : i < 4) → ld0.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e10 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e10 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 4 1 .x18 (by decide) 40 46 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 47) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 4 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 4) → ld1.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 4 2 .x19 (by decide) 72 47 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 48) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 4 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 4) → ld2.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 4 3 .x20 (by decide) 104 48 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 49) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 4 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 4) → ld3.getMem (word (source 4 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 4 0 .x17 0 49 (by omega) dims (by omega) access DRL3 rfl PCL3 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 50) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 4 0) := (congrFun GR0 .x11).trans DRL3
    have O0x0 : st0.getMem (word (destination 4 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL3x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL3x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL3x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL3x3
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 4 1 .x18 8 50 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 51) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 4 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 4 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 4 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 4 2 .x19 16 51 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 52) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 4 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 4 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 4 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 4 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 4 3 .x20 24 52 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 53) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 4 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 4 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 4 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 4 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 4 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 4 image S 3780691 1) 53 (by omega) PCS3 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 4 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O3x0
    have OUT1 : gfin.getMem (word (destination 4 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O3x1
    have OUT2 : gfin.getMem (word (destination 4 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O3x2
    have OUT3 : gfin.getMem (word (destination 4 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O3x3
    have outs : ∀ i : Fin 4, gfin.getMem (word (destination 4 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
    exact finish basis pos hn hp S gfin (((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo R8).thenDo R9).thenDo R10).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 5: dispatch, then block K5 at image index 56
  · have dims : 5 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 5 = destination 5 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 5 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 5 := rfl
    have in0 : ∀ i, (h : i < 5) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 5 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 5 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 5) → e1.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 5 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 5 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 5) → e2.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 5 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 5 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 5) → e3.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 5 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 5 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 5) → e4.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 5 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 5 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 5) → e5.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 5 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 5 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 5) → e6.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-7) 284 12 (by omega) PC6 cnt_e6 (by decide) rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 5 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 5 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 5) → e7.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨e8, R8, PC8, A8, B8, C8, M8⟩ :=
      dispatch_fall (dimensionRegions p 5 image S 3780691 1) (-6) 216 14 (by omega) PC7 cnt_e7 (by decide) rfl rfl
    have sr_e8 : e8.getReg .x10 = word DIMENSION_INPUT_BASE := A8.trans sr_e7
    have dr_e8 : e8.getReg .x11 = word (destination 5 0) := B8.trans dr_e7
    have cnt_e8 : e8.getReg .x12 = word 5 := C8.trans cnt_e7
    have in_e8 : ∀ i, (h : i < 5) → e8.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M8 _).trans (in_e7 i h)
    obtain ⟨e9, R9, PC9, A9, B9, C9, M9⟩ :=
      dispatch_taken (dimensionRegions p 5 image S 3780691 1) (-5) 156 16 56 (by omega) PC8 cnt_e8 rfl rfl rfl rfl
    have sr_e9 : e9.getReg .x10 = word DIMENSION_INPUT_BASE := A9.trans sr_e8
    have dr_e9 : e9.getReg .x11 = word (destination 5 0) := B9.trans dr_e8
    have cnt_e9 : e9.getReg .x12 = word 5 := C9.trans cnt_e8
    have in_e9 : ∀ i, (h : i < 5) → e9.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M9 _).trans (in_e8 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 5 0 .x17 (by decide) 8 56 (by omega) dims (by omega) access sr_e9 rfl PC9 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 57) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e9
    have DRL0 : ld0.getReg .x11 = word (destination 5 0) := (KR0 .x11 (by decide)).trans dr_e9
    have INL0 : ∀ i, (h : i < 5) → ld0.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e9 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e9 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 5 1 .x18 (by decide) 48 57 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 58) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 5 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 5) → ld1.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 5 2 .x19 (by decide) 88 58 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 59) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 5 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 5) → ld2.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 5 3 .x20 (by decide) 128 59 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 60) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 5 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 5) → ld3.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 5 4 .x21 (by decide) 168 60 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 61) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 5 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 5) → ld4.getMem (word (source 5 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 5 0 .x17 0 61 (by omega) dims (by omega) access DRL4 rfl PCL4 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 62) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 5 0) := (congrFun GR0 .x11).trans DRL4
    have O0x0 : st0.getMem (word (destination 5 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL4x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL4x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL4x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL4x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL4x4
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 5 1 .x18 8 62 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 63) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 5 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 5 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 5 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 5 2 .x19 16 63 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 64) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 5 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 5 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 5 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 5 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 5 3 .x20 24 64 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 65) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 5 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 5 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 5 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 5 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 5 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 5 4 .x21 32 65 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 66) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 5 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 5 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 5 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 5 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 5 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 5 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 5 image S 3780691 1) 66 (by omega) PCS4 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 5 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O4x0
    have OUT1 : gfin.getMem (word (destination 5 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O4x1
    have OUT2 : gfin.getMem (word (destination 5 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O4x2
    have OUT3 : gfin.getMem (word (destination 5 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O4x3
    have OUT4 : gfin.getMem (word (destination 5 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O4x4
    have outs : ∀ i : Fin 5, gfin.getMem (word (destination 5 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
    exact finish basis pos hn hp S gfin ((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo R8).thenDo R9).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 6: dispatch, then block K6 at image index 69
  · have dims : 6 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 6 = destination 6 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 6 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 6 := rfl
    have in0 : ∀ i, (h : i < 6) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 6 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 6 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 6) → e1.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 6 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 6 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 6) → e2.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 6 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 6 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 6) → e3.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 6 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 6 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 6) → e4.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 6 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 6 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 6) → e5.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 6 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 6 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 6) → e6.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_fall (dimensionRegions p 6 image S 3780691 1) (-7) 284 12 (by omega) PC6 cnt_e6 (by decide) rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 6 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 6 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 6) → e7.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨e8, R8, PC8, A8, B8, C8, M8⟩ :=
      dispatch_taken (dimensionRegions p 6 image S 3780691 1) (-6) 216 14 69 (by omega) PC7 cnt_e7 rfl rfl rfl rfl
    have sr_e8 : e8.getReg .x10 = word DIMENSION_INPUT_BASE := A8.trans sr_e7
    have dr_e8 : e8.getReg .x11 = word (destination 6 0) := B8.trans dr_e7
    have cnt_e8 : e8.getReg .x12 = word 6 := C8.trans cnt_e7
    have in_e8 : ∀ i, (h : i < 6) → e8.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M8 _).trans (in_e7 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 6 0 .x17 (by decide) 8 69 (by omega) dims (by omega) access sr_e8 rfl PC8 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 70) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e8
    have DRL0 : ld0.getReg .x11 = word (destination 6 0) := (KR0 .x11 (by decide)).trans dr_e8
    have INL0 : ∀ i, (h : i < 6) → ld0.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e8 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e8 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 6 1 .x18 (by decide) 56 70 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 71) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 6 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 6) → ld1.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 6 2 .x19 (by decide) 104 71 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 72) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 6 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 6) → ld2.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 6 3 .x20 (by decide) 152 72 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 73) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 6 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 6) → ld3.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 6 4 .x21 (by decide) 200 73 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 74) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 6 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 6) → ld4.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 6 5 .x22 (by decide) 248 74 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 75) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 6 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 6) → ld5.getMem (word (source 6 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 6 0 .x17 0 75 (by omega) dims (by omega) access DRL5 rfl PCL5 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 76) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 6 0) := (congrFun GR0 .x11).trans DRL5
    have O0x0 : st0.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL5x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL5x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL5x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL5x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL5x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL5x5
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 6 1 .x18 8 76 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 77) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 6 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 6 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 6 2 .x19 16 77 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 78) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 6 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 6 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 6 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 6 3 .x20 24 78 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 79) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 6 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 6 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 6 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 6 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 6 4 .x21 32 79 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 80) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 6 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 6 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 6 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 6 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 6 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 6 5 .x22 40 80 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 81) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 6 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 6 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 6 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 6 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 6 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 6 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 6 image S 3780691 1) 81 (by omega) PCS5 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 6 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O5x0
    have OUT1 : gfin.getMem (word (destination 6 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O5x1
    have OUT2 : gfin.getMem (word (destination 6 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O5x2
    have OUT3 : gfin.getMem (word (destination 6 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O5x3
    have OUT4 : gfin.getMem (word (destination 6 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O5x4
    have OUT5 : gfin.getMem (word (destination 6 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O5x5
    have outs : ∀ i : Fin 6, gfin.getMem (word (destination 6 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
    exact finish basis pos hn hp S gfin (((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo R8).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 7: dispatch, then block K7 at image index 84
  · have dims : 7 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 7 = destination 7 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 7 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 7 := rfl
    have in0 : ∀ i, (h : i < 7) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 7 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 7 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 7 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 7) → e1.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 7 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 7 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 7 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 7) → e2.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 7 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 7 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 7 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 7) → e3.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 7 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 7 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 7 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 7) → e4.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 7 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 7 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 7 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 7) → e5.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_fall (dimensionRegions p 7 image S 3780691 1) (-8) 360 10 (by omega) PC5 cnt_e5 (by decide) rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 7 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 7 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 7) → e6.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨e7, R7, PC7, A7, B7, C7, M7⟩ :=
      dispatch_taken (dimensionRegions p 7 image S 3780691 1) (-7) 284 12 84 (by omega) PC6 cnt_e6 rfl rfl rfl rfl
    have sr_e7 : e7.getReg .x10 = word DIMENSION_INPUT_BASE := A7.trans sr_e6
    have dr_e7 : e7.getReg .x11 = word (destination 7 0) := B7.trans dr_e6
    have cnt_e7 : e7.getReg .x12 = word 7 := C7.trans cnt_e6
    have in_e7 : ∀ i, (h : i < 7) → e7.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M7 _).trans (in_e6 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 7 0 .x17 (by decide) 8 84 (by omega) dims (by omega) access sr_e7 rfl PC7 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 85) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e7
    have DRL0 : ld0.getReg .x11 = word (destination 7 0) := (KR0 .x11 (by decide)).trans dr_e7
    have INL0 : ∀ i, (h : i < 7) → ld0.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e7 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e7 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 7 1 .x18 (by decide) 64 85 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 86) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 7 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 7) → ld1.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 7 2 .x19 (by decide) 120 86 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 87) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 7 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 7) → ld2.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 7 3 .x20 (by decide) 176 87 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 88) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 7 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 7) → ld3.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 7 4 .x21 (by decide) 232 88 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 89) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 7 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 7) → ld4.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 7 5 .x22 (by decide) 288 89 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 90) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 7 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 7) → ld5.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 7 6 .x23 (by decide) 344 90 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 91) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 7 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 7) → ld6.getMem (word (source 7 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 7 0 .x17 0 91 (by omega) dims (by omega) access DRL6 rfl PCL6 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 92) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 7 0) := (congrFun GR0 .x11).trans DRL6
    have O0x0 : st0.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL6x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL6x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL6x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL6x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL6x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL6x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL6x6
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 7 1 .x18 8 92 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 93) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 7 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 7 2 .x19 16 93 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 94) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 7 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 7 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 7 3 .x20 24 94 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 95) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 7 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 7 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 7 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 7 4 .x21 32 95 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 96) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 7 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 7 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 7 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 7 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 7 5 .x22 40 96 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 97) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 7 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 7 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 7 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 7 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 7 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 7 6 .x23 48 97 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 98) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 7 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 7 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 7 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 7 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 7 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 7 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 7 image S 3780691 1) 98 (by omega) PCS6 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 7 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x0
    have OUT1 : gfin.getMem (word (destination 7 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x1
    have OUT2 : gfin.getMem (word (destination 7 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x2
    have OUT3 : gfin.getMem (word (destination 7 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x3
    have OUT4 : gfin.getMem (word (destination 7 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x4
    have OUT5 : gfin.getMem (word (destination 7 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x5
    have OUT6 : gfin.getMem (word (destination 7 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O6x6
    have outs : ∀ i : Fin 7, gfin.getMem (word (destination 7 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
    exact finish basis pos hn hp S gfin ((((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo R7).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 8: dispatch, then block K8 at image index 101
  · have dims : 8 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 8 = destination 8 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 8 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 8 := rfl
    have in0 : ∀ i, (h : i < 8) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 8 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 8 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 8 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 8) → e1.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 8 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 8 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 8 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 8) → e2.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 8 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 8 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 8 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 8) → e3.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 8 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 8 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 8 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 8) → e4.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_fall (dimensionRegions p 8 image S 3780691 1) (-9) 444 8 (by omega) PC4 cnt_e4 (by decide) rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 8 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 8 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 8) → e5.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨e6, R6, PC6, A6, B6, C6, M6⟩ :=
      dispatch_taken (dimensionRegions p 8 image S 3780691 1) (-8) 360 10 101 (by omega) PC5 cnt_e5 rfl rfl rfl rfl
    have sr_e6 : e6.getReg .x10 = word DIMENSION_INPUT_BASE := A6.trans sr_e5
    have dr_e6 : e6.getReg .x11 = word (destination 8 0) := B6.trans dr_e5
    have cnt_e6 : e6.getReg .x12 = word 8 := C6.trans cnt_e5
    have in_e6 : ∀ i, (h : i < 8) → e6.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M6 _).trans (in_e5 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 8 0 .x17 (by decide) 8 101 (by omega) dims (by omega) access sr_e6 rfl PC6 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 102) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e6
    have DRL0 : ld0.getReg .x11 = word (destination 8 0) := (KR0 .x11 (by decide)).trans dr_e6
    have INL0 : ∀ i, (h : i < 8) → ld0.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e6 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e6 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 8 1 .x18 (by decide) 72 102 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 103) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 8 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 8) → ld1.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 8 2 .x19 (by decide) 136 103 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 104) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 8 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 8) → ld2.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 8 3 .x20 (by decide) 200 104 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 105) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 8 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 8) → ld3.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 8 4 .x21 (by decide) 264 105 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 106) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 8 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 8) → ld4.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 8 5 .x22 (by decide) 328 106 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 107) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 8 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 8) → ld5.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 8 6 .x23 (by decide) 392 107 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 108) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 8 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 8) → ld6.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨ld7, L7, PCraw7, VR7, KR7, MR7⟩ :=
      load_step 8 7 .x24 (by decide) 456 108 (by omega) dims (by omega) access SRL6 rfl PCL6 rfl
    have PCL7 : ld7.pc = word (4096 + 4 * 109) := PCraw7
    have SRL7 : ld7.getReg .x10 = word DIMENSION_INPUT_BASE := (KR7 .x10 (by decide)).trans SRL6
    have DRL7 : ld7.getReg .x11 = word (destination 8 0) := (KR7 .x11 (by decide)).trans DRL6
    have INL7 : ∀ i, (h : i < 8) → ld7.getMem (word (source 8 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR7 _).trans (INL6 i h)
    have VL7x7 : ld7.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := VR7.trans (INL6 7 (by omega))
    have VL7x0 : ld7.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR7 .x17 (by decide)).trans VL6x0
    have VL7x1 : ld7.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR7 .x18 (by decide)).trans VL6x1
    have VL7x2 : ld7.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR7 .x19 (by decide)).trans VL6x2
    have VL7x3 : ld7.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR7 .x20 (by decide)).trans VL6x3
    have VL7x4 : ld7.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR7 .x21 (by decide)).trans VL6x4
    have VL7x5 : ld7.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR7 .x22 (by decide)).trans VL6x5
    have VL7x6 : ld7.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR7 .x23 (by decide)).trans VL6x6
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 8 0 .x17 0 109 (by omega) dims (by omega) access DRL7 rfl PCL7 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 110) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 8 0) := (congrFun GR0 .x11).trans DRL7
    have O0x0 : st0.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL7x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL7x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL7x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL7x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL7x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL7x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL7x6
    have W0x7 : st0.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x24).trans VL7x7
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 8 1 .x18 8 110 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 111) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 8 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    have W1x7 : st1.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x24).trans W0x7
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 8 2 .x19 16 111 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 112) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 8 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    have W2x7 : st2.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x24).trans W1x7
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 8 3 .x20 24 112 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 113) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 8 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 8 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    have W3x7 : st3.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x24).trans W2x7
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 8 4 .x21 32 113 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 114) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 8 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 8 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 8 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    have W4x7 : st4.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x24).trans W3x7
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 8 5 .x22 40 114 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 115) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 8 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 8 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 8 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 8 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    have W5x7 : st5.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x24).trans W4x7
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 8 6 .x23 48 115 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 116) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 8 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 8 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 8 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 8 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 8 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    have W6x7 : st6.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x24).trans W5x7
    obtain ⟨st7, S7, PCrawS7, GR7, MS7⟩ :=
      store_step 8 7 .x24 56 116 (by omega) dims (by omega) access DRS6 rfl PCS6 rfl
    have PCS7 : st7.pc = word (4096 + 4 * 117) := PCrawS7
    have DRS7 : st7.getReg .x11 = word (destination 8 0) := (congrFun GR7 .x11).trans DRS6
    have O7x7 : st7.getMem (word (destination 8 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_pos rfl]; exact W6x7
    have O7x0 : st7.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x0
    have O7x1 : st7.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x1
    have O7x2 : st7.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x2
    have O7x3 : st7.getMem (word (destination 8 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x3
    have O7x4 : st7.getMem (word (destination 8 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x4
    have O7x5 : st7.getMem (word (destination 8 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x5
    have O7x6 : st7.getMem (word (destination 8 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x6
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 8 image S 3780691 1) 117 (by omega) PCS7 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 8 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x0
    have OUT1 : gfin.getMem (word (destination 8 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x1
    have OUT2 : gfin.getMem (word (destination 8 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x2
    have OUT3 : gfin.getMem (word (destination 8 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x3
    have OUT4 : gfin.getMem (word (destination 8 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x4
    have OUT5 : gfin.getMem (word (destination 8 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x5
    have OUT6 : gfin.getMem (word (destination 8 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x6
    have OUT7 : gfin.getMem (word (destination 8 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (MT _).trans O7x7
    have outs : ∀ i : Fin 8, gfin.getMem (word (destination 8 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
      · exact OUT7
    exact finish basis pos hn hp S gfin (((((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo R6).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo L7).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo S7).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 9: dispatch, then block K9 at image index 120
  · have dims : 9 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 9 = destination 9 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 9 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 9 := rfl
    have in0 : ∀ i, (h : i < 9) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 9 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 9 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 9 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 9) → e1.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 9 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 9 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 9 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 9) → e2.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 9 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 9 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 9 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 9) → e3.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_fall (dimensionRegions p 9 image S 3780691 1) (-10) 536 6 (by omega) PC3 cnt_e3 (by decide) rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 9 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 9 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 9) → e4.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨e5, R5, PC5, A5, B5, C5, M5⟩ :=
      dispatch_taken (dimensionRegions p 9 image S 3780691 1) (-9) 444 8 120 (by omega) PC4 cnt_e4 rfl rfl rfl rfl
    have sr_e5 : e5.getReg .x10 = word DIMENSION_INPUT_BASE := A5.trans sr_e4
    have dr_e5 : e5.getReg .x11 = word (destination 9 0) := B5.trans dr_e4
    have cnt_e5 : e5.getReg .x12 = word 9 := C5.trans cnt_e4
    have in_e5 : ∀ i, (h : i < 9) → e5.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M5 _).trans (in_e4 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 9 0 .x17 (by decide) 8 120 (by omega) dims (by omega) access sr_e5 rfl PC5 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 121) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e5
    have DRL0 : ld0.getReg .x11 = word (destination 9 0) := (KR0 .x11 (by decide)).trans dr_e5
    have INL0 : ∀ i, (h : i < 9) → ld0.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e5 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e5 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 9 1 .x18 (by decide) 80 121 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 122) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 9 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 9) → ld1.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 9 2 .x19 (by decide) 152 122 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 123) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 9 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 9) → ld2.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 9 3 .x20 (by decide) 224 123 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 124) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 9 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 9) → ld3.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 9 4 .x21 (by decide) 296 124 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 125) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 9 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 9) → ld4.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 9 5 .x22 (by decide) 368 125 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 126) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 9 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 9) → ld5.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 9 6 .x23 (by decide) 440 126 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 127) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 9 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 9) → ld6.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨ld7, L7, PCraw7, VR7, KR7, MR7⟩ :=
      load_step 9 7 .x24 (by decide) 512 127 (by omega) dims (by omega) access SRL6 rfl PCL6 rfl
    have PCL7 : ld7.pc = word (4096 + 4 * 128) := PCraw7
    have SRL7 : ld7.getReg .x10 = word DIMENSION_INPUT_BASE := (KR7 .x10 (by decide)).trans SRL6
    have DRL7 : ld7.getReg .x11 = word (destination 9 0) := (KR7 .x11 (by decide)).trans DRL6
    have INL7 : ∀ i, (h : i < 9) → ld7.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR7 _).trans (INL6 i h)
    have VL7x7 : ld7.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := VR7.trans (INL6 7 (by omega))
    have VL7x0 : ld7.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR7 .x17 (by decide)).trans VL6x0
    have VL7x1 : ld7.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR7 .x18 (by decide)).trans VL6x1
    have VL7x2 : ld7.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR7 .x19 (by decide)).trans VL6x2
    have VL7x3 : ld7.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR7 .x20 (by decide)).trans VL6x3
    have VL7x4 : ld7.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR7 .x21 (by decide)).trans VL6x4
    have VL7x5 : ld7.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR7 .x22 (by decide)).trans VL6x5
    have VL7x6 : ld7.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR7 .x23 (by decide)).trans VL6x6
    obtain ⟨ld8, L8, PCraw8, VR8, KR8, MR8⟩ :=
      load_step 9 8 .x25 (by decide) 584 128 (by omega) dims (by omega) access SRL7 rfl PCL7 rfl
    have PCL8 : ld8.pc = word (4096 + 4 * 129) := PCraw8
    have SRL8 : ld8.getReg .x10 = word DIMENSION_INPUT_BASE := (KR8 .x10 (by decide)).trans SRL7
    have DRL8 : ld8.getReg .x11 = word (destination 9 0) := (KR8 .x11 (by decide)).trans DRL7
    have INL8 : ∀ i, (h : i < 9) → ld8.getMem (word (source 9 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR8 _).trans (INL7 i h)
    have VL8x8 : ld8.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := VR8.trans (INL7 8 (by omega))
    have VL8x0 : ld8.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR8 .x17 (by decide)).trans VL7x0
    have VL8x1 : ld8.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR8 .x18 (by decide)).trans VL7x1
    have VL8x2 : ld8.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR8 .x19 (by decide)).trans VL7x2
    have VL8x3 : ld8.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR8 .x20 (by decide)).trans VL7x3
    have VL8x4 : ld8.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR8 .x21 (by decide)).trans VL7x4
    have VL8x5 : ld8.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR8 .x22 (by decide)).trans VL7x5
    have VL8x6 : ld8.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR8 .x23 (by decide)).trans VL7x6
    have VL8x7 : ld8.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR8 .x24 (by decide)).trans VL7x7
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 9 0 .x17 0 129 (by omega) dims (by omega) access DRL8 rfl PCL8 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 130) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 9 0) := (congrFun GR0 .x11).trans DRL8
    have O0x0 : st0.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL8x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL8x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL8x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL8x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL8x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL8x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL8x6
    have W0x7 : st0.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x24).trans VL8x7
    have W0x8 : st0.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x25).trans VL8x8
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 9 1 .x18 8 130 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 131) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 9 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    have W1x7 : st1.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x24).trans W0x7
    have W1x8 : st1.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x25).trans W0x8
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 9 2 .x19 16 131 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 132) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 9 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    have W2x7 : st2.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x24).trans W1x7
    have W2x8 : st2.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x25).trans W1x8
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 9 3 .x20 24 132 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 133) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 9 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    have W3x7 : st3.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x24).trans W2x7
    have W3x8 : st3.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x25).trans W2x8
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 9 4 .x21 32 133 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 134) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 9 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 9 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    have W4x7 : st4.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x24).trans W3x7
    have W4x8 : st4.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x25).trans W3x8
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 9 5 .x22 40 134 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 135) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 9 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 9 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 9 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    have W5x7 : st5.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x24).trans W4x7
    have W5x8 : st5.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x25).trans W4x8
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 9 6 .x23 48 135 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 136) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 9 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 9 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 9 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 9 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    have W6x7 : st6.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x24).trans W5x7
    have W6x8 : st6.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x25).trans W5x8
    obtain ⟨st7, S7, PCrawS7, GR7, MS7⟩ :=
      store_step 9 7 .x24 56 136 (by omega) dims (by omega) access DRS6 rfl PCS6 rfl
    have PCS7 : st7.pc = word (4096 + 4 * 137) := PCrawS7
    have DRS7 : st7.getReg .x11 = word (destination 9 0) := (congrFun GR7 .x11).trans DRS6
    have O7x7 : st7.getMem (word (destination 9 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_pos rfl]; exact W6x7
    have O7x0 : st7.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x0
    have O7x1 : st7.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x1
    have O7x2 : st7.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x2
    have O7x3 : st7.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x3
    have O7x4 : st7.getMem (word (destination 9 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x4
    have O7x5 : st7.getMem (word (destination 9 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x5
    have O7x6 : st7.getMem (word (destination 9 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x6
    have W7x8 : st7.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x25).trans W6x8
    obtain ⟨st8, S8, PCrawS8, GR8, MS8⟩ :=
      store_step 9 8 .x25 64 137 (by omega) dims (by omega) access DRS7 rfl PCS7 rfl
    have PCS8 : st8.pc = word (4096 + 4 * 138) := PCrawS8
    have DRS8 : st8.getReg .x11 = word (destination 9 0) := (congrFun GR8 .x11).trans DRS7
    have O8x8 : st8.getMem (word (destination 9 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_pos rfl]; exact W7x8
    have O8x0 : st8.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x0
    have O8x1 : st8.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x1
    have O8x2 : st8.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x2
    have O8x3 : st8.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x3
    have O8x4 : st8.getMem (word (destination 9 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x4
    have O8x5 : st8.getMem (word (destination 9 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x5
    have O8x6 : st8.getMem (word (destination 9 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x6
    have O8x7 : st8.getMem (word (destination 9 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x7
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 9 image S 3780691 1) 138 (by omega) PCS8 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 9 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x0
    have OUT1 : gfin.getMem (word (destination 9 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x1
    have OUT2 : gfin.getMem (word (destination 9 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x2
    have OUT3 : gfin.getMem (word (destination 9 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x3
    have OUT4 : gfin.getMem (word (destination 9 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x4
    have OUT5 : gfin.getMem (word (destination 9 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x5
    have OUT6 : gfin.getMem (word (destination 9 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x6
    have OUT7 : gfin.getMem (word (destination 9 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x7
    have OUT8 : gfin.getMem (word (destination 9 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (MT _).trans O8x8
    have outs : ∀ i : Fin 9, gfin.getMem (word (destination 9 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
      · exact OUT7
      · exact OUT8
    exact finish basis pos hn hp S gfin ((((((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo R5).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo L7).thenDo L8).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo S7).thenDo S8).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 10: dispatch, then block K10 at image index 141
  · have dims : 10 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 10 = destination 10 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 10 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 10 := rfl
    have in0 : ∀ i, (h : i < 10) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 10 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 10 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 10 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 10) → e1.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 10 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 10 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 10 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 10) → e2.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_fall (dimensionRegions p 10 image S 3780691 1) (-11) 636 4 (by omega) PC2 cnt_e2 (by decide) rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 10 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 10 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 10) → e3.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨e4, R4, PC4, A4, B4, C4, M4⟩ :=
      dispatch_taken (dimensionRegions p 10 image S 3780691 1) (-10) 536 6 141 (by omega) PC3 cnt_e3 rfl rfl rfl rfl
    have sr_e4 : e4.getReg .x10 = word DIMENSION_INPUT_BASE := A4.trans sr_e3
    have dr_e4 : e4.getReg .x11 = word (destination 10 0) := B4.trans dr_e3
    have cnt_e4 : e4.getReg .x12 = word 10 := C4.trans cnt_e3
    have in_e4 : ∀ i, (h : i < 10) → e4.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M4 _).trans (in_e3 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 10 0 .x17 (by decide) 8 141 (by omega) dims (by omega) access sr_e4 rfl PC4 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 142) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e4
    have DRL0 : ld0.getReg .x11 = word (destination 10 0) := (KR0 .x11 (by decide)).trans dr_e4
    have INL0 : ∀ i, (h : i < 10) → ld0.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e4 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e4 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 10 1 .x18 (by decide) 88 142 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 143) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 10 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 10) → ld1.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 10 2 .x19 (by decide) 168 143 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 144) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 10 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 10) → ld2.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 10 3 .x20 (by decide) 248 144 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 145) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 10 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 10) → ld3.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 10 4 .x21 (by decide) 328 145 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 146) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 10 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 10) → ld4.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 10 5 .x22 (by decide) 408 146 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 147) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 10 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 10) → ld5.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 10 6 .x23 (by decide) 488 147 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 148) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 10 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 10) → ld6.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨ld7, L7, PCraw7, VR7, KR7, MR7⟩ :=
      load_step 10 7 .x24 (by decide) 568 148 (by omega) dims (by omega) access SRL6 rfl PCL6 rfl
    have PCL7 : ld7.pc = word (4096 + 4 * 149) := PCraw7
    have SRL7 : ld7.getReg .x10 = word DIMENSION_INPUT_BASE := (KR7 .x10 (by decide)).trans SRL6
    have DRL7 : ld7.getReg .x11 = word (destination 10 0) := (KR7 .x11 (by decide)).trans DRL6
    have INL7 : ∀ i, (h : i < 10) → ld7.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR7 _).trans (INL6 i h)
    have VL7x7 : ld7.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := VR7.trans (INL6 7 (by omega))
    have VL7x0 : ld7.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR7 .x17 (by decide)).trans VL6x0
    have VL7x1 : ld7.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR7 .x18 (by decide)).trans VL6x1
    have VL7x2 : ld7.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR7 .x19 (by decide)).trans VL6x2
    have VL7x3 : ld7.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR7 .x20 (by decide)).trans VL6x3
    have VL7x4 : ld7.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR7 .x21 (by decide)).trans VL6x4
    have VL7x5 : ld7.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR7 .x22 (by decide)).trans VL6x5
    have VL7x6 : ld7.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR7 .x23 (by decide)).trans VL6x6
    obtain ⟨ld8, L8, PCraw8, VR8, KR8, MR8⟩ :=
      load_step 10 8 .x25 (by decide) 648 149 (by omega) dims (by omega) access SRL7 rfl PCL7 rfl
    have PCL8 : ld8.pc = word (4096 + 4 * 150) := PCraw8
    have SRL8 : ld8.getReg .x10 = word DIMENSION_INPUT_BASE := (KR8 .x10 (by decide)).trans SRL7
    have DRL8 : ld8.getReg .x11 = word (destination 10 0) := (KR8 .x11 (by decide)).trans DRL7
    have INL8 : ∀ i, (h : i < 10) → ld8.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR8 _).trans (INL7 i h)
    have VL8x8 : ld8.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := VR8.trans (INL7 8 (by omega))
    have VL8x0 : ld8.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR8 .x17 (by decide)).trans VL7x0
    have VL8x1 : ld8.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR8 .x18 (by decide)).trans VL7x1
    have VL8x2 : ld8.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR8 .x19 (by decide)).trans VL7x2
    have VL8x3 : ld8.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR8 .x20 (by decide)).trans VL7x3
    have VL8x4 : ld8.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR8 .x21 (by decide)).trans VL7x4
    have VL8x5 : ld8.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR8 .x22 (by decide)).trans VL7x5
    have VL8x6 : ld8.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR8 .x23 (by decide)).trans VL7x6
    have VL8x7 : ld8.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR8 .x24 (by decide)).trans VL7x7
    obtain ⟨ld9, L9, PCraw9, VR9, KR9, MR9⟩ :=
      load_step 10 9 .x26 (by decide) 728 150 (by omega) dims (by omega) access SRL8 rfl PCL8 rfl
    have PCL9 : ld9.pc = word (4096 + 4 * 151) := PCraw9
    have SRL9 : ld9.getReg .x10 = word DIMENSION_INPUT_BASE := (KR9 .x10 (by decide)).trans SRL8
    have DRL9 : ld9.getReg .x11 = word (destination 10 0) := (KR9 .x11 (by decide)).trans DRL8
    have INL9 : ∀ i, (h : i < 10) → ld9.getMem (word (source 10 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR9 _).trans (INL8 i h)
    have VL9x9 : ld9.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := VR9.trans (INL8 9 (by omega))
    have VL9x0 : ld9.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR9 .x17 (by decide)).trans VL8x0
    have VL9x1 : ld9.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR9 .x18 (by decide)).trans VL8x1
    have VL9x2 : ld9.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR9 .x19 (by decide)).trans VL8x2
    have VL9x3 : ld9.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR9 .x20 (by decide)).trans VL8x3
    have VL9x4 : ld9.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR9 .x21 (by decide)).trans VL8x4
    have VL9x5 : ld9.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR9 .x22 (by decide)).trans VL8x5
    have VL9x6 : ld9.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR9 .x23 (by decide)).trans VL8x6
    have VL9x7 : ld9.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR9 .x24 (by decide)).trans VL8x7
    have VL9x8 : ld9.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR9 .x25 (by decide)).trans VL8x8
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 10 0 .x17 0 151 (by omega) dims (by omega) access DRL9 rfl PCL9 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 152) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 10 0) := (congrFun GR0 .x11).trans DRL9
    have O0x0 : st0.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL9x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL9x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL9x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL9x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL9x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL9x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL9x6
    have W0x7 : st0.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x24).trans VL9x7
    have W0x8 : st0.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x25).trans VL9x8
    have W0x9 : st0.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x26).trans VL9x9
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 10 1 .x18 8 152 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 153) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 10 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    have W1x7 : st1.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x24).trans W0x7
    have W1x8 : st1.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x25).trans W0x8
    have W1x9 : st1.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x26).trans W0x9
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 10 2 .x19 16 153 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 154) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 10 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    have W2x7 : st2.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x24).trans W1x7
    have W2x8 : st2.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x25).trans W1x8
    have W2x9 : st2.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x26).trans W1x9
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 10 3 .x20 24 154 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 155) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 10 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    have W3x7 : st3.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x24).trans W2x7
    have W3x8 : st3.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x25).trans W2x8
    have W3x9 : st3.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x26).trans W2x9
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 10 4 .x21 32 155 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 156) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 10 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    have W4x7 : st4.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x24).trans W3x7
    have W4x8 : st4.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x25).trans W3x8
    have W4x9 : st4.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x26).trans W3x9
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 10 5 .x22 40 156 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 157) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 10 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 10 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    have W5x7 : st5.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x24).trans W4x7
    have W5x8 : st5.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x25).trans W4x8
    have W5x9 : st5.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x26).trans W4x9
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 10 6 .x23 48 157 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 158) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 10 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 10 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 10 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    have W6x7 : st6.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x24).trans W5x7
    have W6x8 : st6.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x25).trans W5x8
    have W6x9 : st6.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x26).trans W5x9
    obtain ⟨st7, S7, PCrawS7, GR7, MS7⟩ :=
      store_step 10 7 .x24 56 158 (by omega) dims (by omega) access DRS6 rfl PCS6 rfl
    have PCS7 : st7.pc = word (4096 + 4 * 159) := PCrawS7
    have DRS7 : st7.getReg .x11 = word (destination 10 0) := (congrFun GR7 .x11).trans DRS6
    have O7x7 : st7.getMem (word (destination 10 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_pos rfl]; exact W6x7
    have O7x0 : st7.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x0
    have O7x1 : st7.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x1
    have O7x2 : st7.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x2
    have O7x3 : st7.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x3
    have O7x4 : st7.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x4
    have O7x5 : st7.getMem (word (destination 10 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x5
    have O7x6 : st7.getMem (word (destination 10 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x6
    have W7x8 : st7.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x25).trans W6x8
    have W7x9 : st7.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x26).trans W6x9
    obtain ⟨st8, S8, PCrawS8, GR8, MS8⟩ :=
      store_step 10 8 .x25 64 159 (by omega) dims (by omega) access DRS7 rfl PCS7 rfl
    have PCS8 : st8.pc = word (4096 + 4 * 160) := PCrawS8
    have DRS8 : st8.getReg .x11 = word (destination 10 0) := (congrFun GR8 .x11).trans DRS7
    have O8x8 : st8.getMem (word (destination 10 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_pos rfl]; exact W7x8
    have O8x0 : st8.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x0
    have O8x1 : st8.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x1
    have O8x2 : st8.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x2
    have O8x3 : st8.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x3
    have O8x4 : st8.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x4
    have O8x5 : st8.getMem (word (destination 10 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x5
    have O8x6 : st8.getMem (word (destination 10 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x6
    have O8x7 : st8.getMem (word (destination 10 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x7
    have W8x9 : st8.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x26).trans W7x9
    obtain ⟨st9, S9, PCrawS9, GR9, MS9⟩ :=
      store_step 10 9 .x26 72 160 (by omega) dims (by omega) access DRS8 rfl PCS8 rfl
    have PCS9 : st9.pc = word (4096 + 4 * 161) := PCrawS9
    have DRS9 : st9.getReg .x11 = word (destination 10 0) := (congrFun GR9 .x11).trans DRS8
    have O9x9 : st9.getMem (word (destination 10 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_pos rfl]; exact W8x9
    have O9x0 : st9.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x0
    have O9x1 : st9.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x1
    have O9x2 : st9.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x2
    have O9x3 : st9.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x3
    have O9x4 : st9.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x4
    have O9x5 : st9.getMem (word (destination 10 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x5
    have O9x6 : st9.getMem (word (destination 10 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x6
    have O9x7 : st9.getMem (word (destination 10 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x7
    have O9x8 : st9.getMem (word (destination 10 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x8
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 10 image S 3780691 1) 161 (by omega) PCS9 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 10 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x0
    have OUT1 : gfin.getMem (word (destination 10 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x1
    have OUT2 : gfin.getMem (word (destination 10 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x2
    have OUT3 : gfin.getMem (word (destination 10 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x3
    have OUT4 : gfin.getMem (word (destination 10 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x4
    have OUT5 : gfin.getMem (word (destination 10 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x5
    have OUT6 : gfin.getMem (word (destination 10 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x6
    have OUT7 : gfin.getMem (word (destination 10 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x7
    have OUT8 : gfin.getMem (word (destination 10 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x8
    have OUT9 : gfin.getMem (word (destination 10 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (MT _).trans O9x9
    have outs : ∀ i : Fin 10, gfin.getMem (word (destination 10 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
      · exact OUT7
      · exact OUT8
      · exact OUT9
    exact finish basis pos hn hp S gfin (((((((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo R4).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo L7).thenDo L8).thenDo L9).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo S7).thenDo S8).thenDo S9).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 11: dispatch, then block K11 at image index 164
  · have dims : 11 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 11 = destination 11 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 11 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 11 := rfl
    have in0 : ∀ i, (h : i < 11) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 11 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 11 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 11 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 11) → e1.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_fall (dimensionRegions p 11 image S 3780691 1) (-12) 744 2 (by omega) PC1 cnt_e1 (by decide) rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 11 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 11 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 11) → e2.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨e3, R3, PC3, A3, B3, C3, M3⟩ :=
      dispatch_taken (dimensionRegions p 11 image S 3780691 1) (-11) 636 4 164 (by omega) PC2 cnt_e2 rfl rfl rfl rfl
    have sr_e3 : e3.getReg .x10 = word DIMENSION_INPUT_BASE := A3.trans sr_e2
    have dr_e3 : e3.getReg .x11 = word (destination 11 0) := B3.trans dr_e2
    have cnt_e3 : e3.getReg .x12 = word 11 := C3.trans cnt_e2
    have in_e3 : ∀ i, (h : i < 11) → e3.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M3 _).trans (in_e2 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 11 0 .x17 (by decide) 8 164 (by omega) dims (by omega) access sr_e3 rfl PC3 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 165) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e3
    have DRL0 : ld0.getReg .x11 = word (destination 11 0) := (KR0 .x11 (by decide)).trans dr_e3
    have INL0 : ∀ i, (h : i < 11) → ld0.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e3 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e3 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 11 1 .x18 (by decide) 96 165 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 166) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 11 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 11) → ld1.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 11 2 .x19 (by decide) 184 166 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 167) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 11 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 11) → ld2.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 11 3 .x20 (by decide) 272 167 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 168) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 11 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 11) → ld3.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 11 4 .x21 (by decide) 360 168 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 169) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 11 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 11) → ld4.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 11 5 .x22 (by decide) 448 169 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 170) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 11 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 11) → ld5.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 11 6 .x23 (by decide) 536 170 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 171) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 11 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 11) → ld6.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨ld7, L7, PCraw7, VR7, KR7, MR7⟩ :=
      load_step 11 7 .x24 (by decide) 624 171 (by omega) dims (by omega) access SRL6 rfl PCL6 rfl
    have PCL7 : ld7.pc = word (4096 + 4 * 172) := PCraw7
    have SRL7 : ld7.getReg .x10 = word DIMENSION_INPUT_BASE := (KR7 .x10 (by decide)).trans SRL6
    have DRL7 : ld7.getReg .x11 = word (destination 11 0) := (KR7 .x11 (by decide)).trans DRL6
    have INL7 : ∀ i, (h : i < 11) → ld7.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR7 _).trans (INL6 i h)
    have VL7x7 : ld7.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := VR7.trans (INL6 7 (by omega))
    have VL7x0 : ld7.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR7 .x17 (by decide)).trans VL6x0
    have VL7x1 : ld7.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR7 .x18 (by decide)).trans VL6x1
    have VL7x2 : ld7.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR7 .x19 (by decide)).trans VL6x2
    have VL7x3 : ld7.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR7 .x20 (by decide)).trans VL6x3
    have VL7x4 : ld7.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR7 .x21 (by decide)).trans VL6x4
    have VL7x5 : ld7.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR7 .x22 (by decide)).trans VL6x5
    have VL7x6 : ld7.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR7 .x23 (by decide)).trans VL6x6
    obtain ⟨ld8, L8, PCraw8, VR8, KR8, MR8⟩ :=
      load_step 11 8 .x25 (by decide) 712 172 (by omega) dims (by omega) access SRL7 rfl PCL7 rfl
    have PCL8 : ld8.pc = word (4096 + 4 * 173) := PCraw8
    have SRL8 : ld8.getReg .x10 = word DIMENSION_INPUT_BASE := (KR8 .x10 (by decide)).trans SRL7
    have DRL8 : ld8.getReg .x11 = word (destination 11 0) := (KR8 .x11 (by decide)).trans DRL7
    have INL8 : ∀ i, (h : i < 11) → ld8.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR8 _).trans (INL7 i h)
    have VL8x8 : ld8.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := VR8.trans (INL7 8 (by omega))
    have VL8x0 : ld8.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR8 .x17 (by decide)).trans VL7x0
    have VL8x1 : ld8.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR8 .x18 (by decide)).trans VL7x1
    have VL8x2 : ld8.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR8 .x19 (by decide)).trans VL7x2
    have VL8x3 : ld8.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR8 .x20 (by decide)).trans VL7x3
    have VL8x4 : ld8.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR8 .x21 (by decide)).trans VL7x4
    have VL8x5 : ld8.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR8 .x22 (by decide)).trans VL7x5
    have VL8x6 : ld8.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR8 .x23 (by decide)).trans VL7x6
    have VL8x7 : ld8.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR8 .x24 (by decide)).trans VL7x7
    obtain ⟨ld9, L9, PCraw9, VR9, KR9, MR9⟩ :=
      load_step 11 9 .x26 (by decide) 800 173 (by omega) dims (by omega) access SRL8 rfl PCL8 rfl
    have PCL9 : ld9.pc = word (4096 + 4 * 174) := PCraw9
    have SRL9 : ld9.getReg .x10 = word DIMENSION_INPUT_BASE := (KR9 .x10 (by decide)).trans SRL8
    have DRL9 : ld9.getReg .x11 = word (destination 11 0) := (KR9 .x11 (by decide)).trans DRL8
    have INL9 : ∀ i, (h : i < 11) → ld9.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR9 _).trans (INL8 i h)
    have VL9x9 : ld9.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := VR9.trans (INL8 9 (by omega))
    have VL9x0 : ld9.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR9 .x17 (by decide)).trans VL8x0
    have VL9x1 : ld9.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR9 .x18 (by decide)).trans VL8x1
    have VL9x2 : ld9.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR9 .x19 (by decide)).trans VL8x2
    have VL9x3 : ld9.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR9 .x20 (by decide)).trans VL8x3
    have VL9x4 : ld9.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR9 .x21 (by decide)).trans VL8x4
    have VL9x5 : ld9.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR9 .x22 (by decide)).trans VL8x5
    have VL9x6 : ld9.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR9 .x23 (by decide)).trans VL8x6
    have VL9x7 : ld9.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR9 .x24 (by decide)).trans VL8x7
    have VL9x8 : ld9.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR9 .x25 (by decide)).trans VL8x8
    obtain ⟨ld10, L10, PCraw10, VR10, KR10, MR10⟩ :=
      load_step 11 10 .x27 (by decide) 888 174 (by omega) dims (by omega) access SRL9 rfl PCL9 rfl
    have PCL10 : ld10.pc = word (4096 + 4 * 175) := PCraw10
    have SRL10 : ld10.getReg .x10 = word DIMENSION_INPUT_BASE := (KR10 .x10 (by decide)).trans SRL9
    have DRL10 : ld10.getReg .x11 = word (destination 11 0) := (KR10 .x11 (by decide)).trans DRL9
    have INL10 : ∀ i, (h : i < 11) → ld10.getMem (word (source 11 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR10 _).trans (INL9 i h)
    have VL10x10 : ld10.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := VR10.trans (INL9 10 (by omega))
    have VL10x0 : ld10.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR10 .x17 (by decide)).trans VL9x0
    have VL10x1 : ld10.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR10 .x18 (by decide)).trans VL9x1
    have VL10x2 : ld10.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR10 .x19 (by decide)).trans VL9x2
    have VL10x3 : ld10.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR10 .x20 (by decide)).trans VL9x3
    have VL10x4 : ld10.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR10 .x21 (by decide)).trans VL9x4
    have VL10x5 : ld10.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR10 .x22 (by decide)).trans VL9x5
    have VL10x6 : ld10.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR10 .x23 (by decide)).trans VL9x6
    have VL10x7 : ld10.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR10 .x24 (by decide)).trans VL9x7
    have VL10x8 : ld10.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR10 .x25 (by decide)).trans VL9x8
    have VL10x9 : ld10.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (KR10 .x26 (by decide)).trans VL9x9
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 11 0 .x17 0 175 (by omega) dims (by omega) access DRL10 rfl PCL10 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 176) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 11 0) := (congrFun GR0 .x11).trans DRL10
    have O0x0 : st0.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL10x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL10x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL10x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL10x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL10x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL10x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL10x6
    have W0x7 : st0.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x24).trans VL10x7
    have W0x8 : st0.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x25).trans VL10x8
    have W0x9 : st0.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x26).trans VL10x9
    have W0x10 : st0.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x27).trans VL10x10
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 11 1 .x18 8 176 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 177) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 11 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    have W1x7 : st1.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x24).trans W0x7
    have W1x8 : st1.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x25).trans W0x8
    have W1x9 : st1.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x26).trans W0x9
    have W1x10 : st1.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x27).trans W0x10
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 11 2 .x19 16 177 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 178) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 11 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    have W2x7 : st2.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x24).trans W1x7
    have W2x8 : st2.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x25).trans W1x8
    have W2x9 : st2.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x26).trans W1x9
    have W2x10 : st2.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x27).trans W1x10
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 11 3 .x20 24 178 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 179) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 11 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    have W3x7 : st3.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x24).trans W2x7
    have W3x8 : st3.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x25).trans W2x8
    have W3x9 : st3.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x26).trans W2x9
    have W3x10 : st3.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x27).trans W2x10
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 11 4 .x21 32 179 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 180) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 11 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    have W4x7 : st4.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x24).trans W3x7
    have W4x8 : st4.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x25).trans W3x8
    have W4x9 : st4.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x26).trans W3x9
    have W4x10 : st4.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x27).trans W3x10
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 11 5 .x22 40 180 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 181) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 11 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    have W5x7 : st5.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x24).trans W4x7
    have W5x8 : st5.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x25).trans W4x8
    have W5x9 : st5.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x26).trans W4x9
    have W5x10 : st5.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x27).trans W4x10
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 11 6 .x23 48 181 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 182) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 11 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 11 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    have W6x7 : st6.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x24).trans W5x7
    have W6x8 : st6.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x25).trans W5x8
    have W6x9 : st6.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x26).trans W5x9
    have W6x10 : st6.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x27).trans W5x10
    obtain ⟨st7, S7, PCrawS7, GR7, MS7⟩ :=
      store_step 11 7 .x24 56 182 (by omega) dims (by omega) access DRS6 rfl PCS6 rfl
    have PCS7 : st7.pc = word (4096 + 4 * 183) := PCrawS7
    have DRS7 : st7.getReg .x11 = word (destination 11 0) := (congrFun GR7 .x11).trans DRS6
    have O7x7 : st7.getMem (word (destination 11 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_pos rfl]; exact W6x7
    have O7x0 : st7.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x0
    have O7x1 : st7.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x1
    have O7x2 : st7.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x2
    have O7x3 : st7.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x3
    have O7x4 : st7.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x4
    have O7x5 : st7.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x5
    have O7x6 : st7.getMem (word (destination 11 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x6
    have W7x8 : st7.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x25).trans W6x8
    have W7x9 : st7.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x26).trans W6x9
    have W7x10 : st7.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x27).trans W6x10
    obtain ⟨st8, S8, PCrawS8, GR8, MS8⟩ :=
      store_step 11 8 .x25 64 183 (by omega) dims (by omega) access DRS7 rfl PCS7 rfl
    have PCS8 : st8.pc = word (4096 + 4 * 184) := PCrawS8
    have DRS8 : st8.getReg .x11 = word (destination 11 0) := (congrFun GR8 .x11).trans DRS7
    have O8x8 : st8.getMem (word (destination 11 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_pos rfl]; exact W7x8
    have O8x0 : st8.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x0
    have O8x1 : st8.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x1
    have O8x2 : st8.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x2
    have O8x3 : st8.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x3
    have O8x4 : st8.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x4
    have O8x5 : st8.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x5
    have O8x6 : st8.getMem (word (destination 11 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x6
    have O8x7 : st8.getMem (word (destination 11 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x7
    have W8x9 : st8.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x26).trans W7x9
    have W8x10 : st8.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x27).trans W7x10
    obtain ⟨st9, S9, PCrawS9, GR9, MS9⟩ :=
      store_step 11 9 .x26 72 184 (by omega) dims (by omega) access DRS8 rfl PCS8 rfl
    have PCS9 : st9.pc = word (4096 + 4 * 185) := PCrawS9
    have DRS9 : st9.getReg .x11 = word (destination 11 0) := (congrFun GR9 .x11).trans DRS8
    have O9x9 : st9.getMem (word (destination 11 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_pos rfl]; exact W8x9
    have O9x0 : st9.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x0
    have O9x1 : st9.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x1
    have O9x2 : st9.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x2
    have O9x3 : st9.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x3
    have O9x4 : st9.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x4
    have O9x5 : st9.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x5
    have O9x6 : st9.getMem (word (destination 11 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x6
    have O9x7 : st9.getMem (word (destination 11 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x7
    have O9x8 : st9.getMem (word (destination 11 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x8
    have W9x10 : st9.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR9 .x27).trans W8x10
    obtain ⟨st10, S10, PCrawS10, GR10, MS10⟩ :=
      store_step 11 10 .x27 80 185 (by omega) dims (by omega) access DRS9 rfl PCS9 rfl
    have PCS10 : st10.pc = word (4096 + 4 * 186) := PCrawS10
    have DRS10 : st10.getReg .x11 = word (destination 11 0) := (congrFun GR10 .x11).trans DRS9
    have O10x10 : st10.getMem (word (destination 11 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_pos rfl]; exact W9x10
    have O10x0 : st10.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x0
    have O10x1 : st10.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x1
    have O10x2 : st10.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x2
    have O10x3 : st10.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x3
    have O10x4 : st10.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x4
    have O10x5 : st10.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x5
    have O10x6 : st10.getMem (word (destination 11 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x6
    have O10x7 : st10.getMem (word (destination 11 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x7
    have O10x8 : st10.getMem (word (destination 11 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x8
    have O10x9 : st10.getMem (word (destination 11 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x9
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 11 image S 3780691 1) 186 (by omega) PCS10 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 11 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x0
    have OUT1 : gfin.getMem (word (destination 11 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x1
    have OUT2 : gfin.getMem (word (destination 11 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x2
    have OUT3 : gfin.getMem (word (destination 11 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x3
    have OUT4 : gfin.getMem (word (destination 11 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x4
    have OUT5 : gfin.getMem (word (destination 11 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x5
    have OUT6 : gfin.getMem (word (destination 11 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x6
    have OUT7 : gfin.getMem (word (destination 11 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x7
    have OUT8 : gfin.getMem (word (destination 11 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x8
    have OUT9 : gfin.getMem (word (destination 11 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x9
    have OUT10 : gfin.getMem (word (destination 11 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (MT _).trans O10x10
    have outs : ∀ i : Fin 11, gfin.getMem (word (destination 11 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
      · exact OUT7
      · exact OUT8
      · exact OUT9
      · exact OUT10
    exact finish basis pos hn hp S gfin ((((((((((((((((((((((((((R1).thenDo R2).thenDo R3).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo L7).thenDo L8).thenDo L9).thenDo L10).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo S7).thenDo S8).thenDo S9).thenDo S10).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 12: dispatch, then block K12 at image index 189
  · have dims : 12 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 12 = destination 12 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 12 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 12 := rfl
    have in0 : ∀ i, (h : i < 12) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_fall (dimensionRegions p 12 image S 3780691 1) (-13) 860 0 (by omega) pc0 cnt0 (by decide) rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 12 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 12 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 12) → e1.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨e2, R2, PC2, A2, B2, C2, M2⟩ :=
      dispatch_taken (dimensionRegions p 12 image S 3780691 1) (-12) 744 2 189 (by omega) PC1 cnt_e1 rfl rfl rfl rfl
    have sr_e2 : e2.getReg .x10 = word DIMENSION_INPUT_BASE := A2.trans sr_e1
    have dr_e2 : e2.getReg .x11 = word (destination 12 0) := B2.trans dr_e1
    have cnt_e2 : e2.getReg .x12 = word 12 := C2.trans cnt_e1
    have in_e2 : ∀ i, (h : i < 12) → e2.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M2 _).trans (in_e1 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 12 0 .x17 (by decide) 8 189 (by omega) dims (by omega) access sr_e2 rfl PC2 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 190) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e2
    have DRL0 : ld0.getReg .x11 = word (destination 12 0) := (KR0 .x11 (by decide)).trans dr_e2
    have INL0 : ∀ i, (h : i < 12) → ld0.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e2 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e2 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 12 1 .x18 (by decide) 104 190 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 191) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 12 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 12) → ld1.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 12 2 .x19 (by decide) 200 191 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 192) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 12 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 12) → ld2.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 12 3 .x20 (by decide) 296 192 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 193) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 12 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 12) → ld3.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 12 4 .x21 (by decide) 392 193 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 194) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 12 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 12) → ld4.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 12 5 .x22 (by decide) 488 194 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 195) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 12 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 12) → ld5.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 12 6 .x23 (by decide) 584 195 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 196) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 12 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 12) → ld6.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨ld7, L7, PCraw7, VR7, KR7, MR7⟩ :=
      load_step 12 7 .x24 (by decide) 680 196 (by omega) dims (by omega) access SRL6 rfl PCL6 rfl
    have PCL7 : ld7.pc = word (4096 + 4 * 197) := PCraw7
    have SRL7 : ld7.getReg .x10 = word DIMENSION_INPUT_BASE := (KR7 .x10 (by decide)).trans SRL6
    have DRL7 : ld7.getReg .x11 = word (destination 12 0) := (KR7 .x11 (by decide)).trans DRL6
    have INL7 : ∀ i, (h : i < 12) → ld7.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR7 _).trans (INL6 i h)
    have VL7x7 : ld7.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := VR7.trans (INL6 7 (by omega))
    have VL7x0 : ld7.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR7 .x17 (by decide)).trans VL6x0
    have VL7x1 : ld7.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR7 .x18 (by decide)).trans VL6x1
    have VL7x2 : ld7.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR7 .x19 (by decide)).trans VL6x2
    have VL7x3 : ld7.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR7 .x20 (by decide)).trans VL6x3
    have VL7x4 : ld7.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR7 .x21 (by decide)).trans VL6x4
    have VL7x5 : ld7.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR7 .x22 (by decide)).trans VL6x5
    have VL7x6 : ld7.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR7 .x23 (by decide)).trans VL6x6
    obtain ⟨ld8, L8, PCraw8, VR8, KR8, MR8⟩ :=
      load_step 12 8 .x25 (by decide) 776 197 (by omega) dims (by omega) access SRL7 rfl PCL7 rfl
    have PCL8 : ld8.pc = word (4096 + 4 * 198) := PCraw8
    have SRL8 : ld8.getReg .x10 = word DIMENSION_INPUT_BASE := (KR8 .x10 (by decide)).trans SRL7
    have DRL8 : ld8.getReg .x11 = word (destination 12 0) := (KR8 .x11 (by decide)).trans DRL7
    have INL8 : ∀ i, (h : i < 12) → ld8.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR8 _).trans (INL7 i h)
    have VL8x8 : ld8.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := VR8.trans (INL7 8 (by omega))
    have VL8x0 : ld8.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR8 .x17 (by decide)).trans VL7x0
    have VL8x1 : ld8.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR8 .x18 (by decide)).trans VL7x1
    have VL8x2 : ld8.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR8 .x19 (by decide)).trans VL7x2
    have VL8x3 : ld8.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR8 .x20 (by decide)).trans VL7x3
    have VL8x4 : ld8.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR8 .x21 (by decide)).trans VL7x4
    have VL8x5 : ld8.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR8 .x22 (by decide)).trans VL7x5
    have VL8x6 : ld8.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR8 .x23 (by decide)).trans VL7x6
    have VL8x7 : ld8.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR8 .x24 (by decide)).trans VL7x7
    obtain ⟨ld9, L9, PCraw9, VR9, KR9, MR9⟩ :=
      load_step 12 9 .x26 (by decide) 872 198 (by omega) dims (by omega) access SRL8 rfl PCL8 rfl
    have PCL9 : ld9.pc = word (4096 + 4 * 199) := PCraw9
    have SRL9 : ld9.getReg .x10 = word DIMENSION_INPUT_BASE := (KR9 .x10 (by decide)).trans SRL8
    have DRL9 : ld9.getReg .x11 = word (destination 12 0) := (KR9 .x11 (by decide)).trans DRL8
    have INL9 : ∀ i, (h : i < 12) → ld9.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR9 _).trans (INL8 i h)
    have VL9x9 : ld9.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := VR9.trans (INL8 9 (by omega))
    have VL9x0 : ld9.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR9 .x17 (by decide)).trans VL8x0
    have VL9x1 : ld9.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR9 .x18 (by decide)).trans VL8x1
    have VL9x2 : ld9.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR9 .x19 (by decide)).trans VL8x2
    have VL9x3 : ld9.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR9 .x20 (by decide)).trans VL8x3
    have VL9x4 : ld9.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR9 .x21 (by decide)).trans VL8x4
    have VL9x5 : ld9.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR9 .x22 (by decide)).trans VL8x5
    have VL9x6 : ld9.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR9 .x23 (by decide)).trans VL8x6
    have VL9x7 : ld9.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR9 .x24 (by decide)).trans VL8x7
    have VL9x8 : ld9.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR9 .x25 (by decide)).trans VL8x8
    obtain ⟨ld10, L10, PCraw10, VR10, KR10, MR10⟩ :=
      load_step 12 10 .x27 (by decide) 968 199 (by omega) dims (by omega) access SRL9 rfl PCL9 rfl
    have PCL10 : ld10.pc = word (4096 + 4 * 200) := PCraw10
    have SRL10 : ld10.getReg .x10 = word DIMENSION_INPUT_BASE := (KR10 .x10 (by decide)).trans SRL9
    have DRL10 : ld10.getReg .x11 = word (destination 12 0) := (KR10 .x11 (by decide)).trans DRL9
    have INL10 : ∀ i, (h : i < 12) → ld10.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR10 _).trans (INL9 i h)
    have VL10x10 : ld10.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := VR10.trans (INL9 10 (by omega))
    have VL10x0 : ld10.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR10 .x17 (by decide)).trans VL9x0
    have VL10x1 : ld10.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR10 .x18 (by decide)).trans VL9x1
    have VL10x2 : ld10.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR10 .x19 (by decide)).trans VL9x2
    have VL10x3 : ld10.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR10 .x20 (by decide)).trans VL9x3
    have VL10x4 : ld10.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR10 .x21 (by decide)).trans VL9x4
    have VL10x5 : ld10.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR10 .x22 (by decide)).trans VL9x5
    have VL10x6 : ld10.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR10 .x23 (by decide)).trans VL9x6
    have VL10x7 : ld10.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR10 .x24 (by decide)).trans VL9x7
    have VL10x8 : ld10.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR10 .x25 (by decide)).trans VL9x8
    have VL10x9 : ld10.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (KR10 .x26 (by decide)).trans VL9x9
    obtain ⟨ld11, L11, PCraw11, VR11, KR11, MR11⟩ :=
      load_step 12 11 .x28 (by decide) 1064 200 (by omega) dims (by omega) access SRL10 rfl PCL10 rfl
    have PCL11 : ld11.pc = word (4096 + 4 * 201) := PCraw11
    have SRL11 : ld11.getReg .x10 = word DIMENSION_INPUT_BASE := (KR11 .x10 (by decide)).trans SRL10
    have DRL11 : ld11.getReg .x11 = word (destination 12 0) := (KR11 .x11 (by decide)).trans DRL10
    have INL11 : ∀ i, (h : i < 12) → ld11.getMem (word (source 12 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR11 _).trans (INL10 i h)
    have VL11x11 : ld11.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := VR11.trans (INL10 11 (by omega))
    have VL11x0 : ld11.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR11 .x17 (by decide)).trans VL10x0
    have VL11x1 : ld11.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR11 .x18 (by decide)).trans VL10x1
    have VL11x2 : ld11.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR11 .x19 (by decide)).trans VL10x2
    have VL11x3 : ld11.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR11 .x20 (by decide)).trans VL10x3
    have VL11x4 : ld11.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR11 .x21 (by decide)).trans VL10x4
    have VL11x5 : ld11.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR11 .x22 (by decide)).trans VL10x5
    have VL11x6 : ld11.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR11 .x23 (by decide)).trans VL10x6
    have VL11x7 : ld11.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR11 .x24 (by decide)).trans VL10x7
    have VL11x8 : ld11.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR11 .x25 (by decide)).trans VL10x8
    have VL11x9 : ld11.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (KR11 .x26 (by decide)).trans VL10x9
    have VL11x10 : ld11.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (KR11 .x27 (by decide)).trans VL10x10
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 12 0 .x17 0 201 (by omega) dims (by omega) access DRL11 rfl PCL11 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 202) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 12 0) := (congrFun GR0 .x11).trans DRL11
    have O0x0 : st0.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL11x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL11x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL11x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL11x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL11x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL11x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL11x6
    have W0x7 : st0.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x24).trans VL11x7
    have W0x8 : st0.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x25).trans VL11x8
    have W0x9 : st0.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x26).trans VL11x9
    have W0x10 : st0.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x27).trans VL11x10
    have W0x11 : st0.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x28).trans VL11x11
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 12 1 .x18 8 202 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 203) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 12 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    have W1x7 : st1.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x24).trans W0x7
    have W1x8 : st1.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x25).trans W0x8
    have W1x9 : st1.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x26).trans W0x9
    have W1x10 : st1.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x27).trans W0x10
    have W1x11 : st1.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x28).trans W0x11
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 12 2 .x19 16 203 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 204) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 12 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    have W2x7 : st2.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x24).trans W1x7
    have W2x8 : st2.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x25).trans W1x8
    have W2x9 : st2.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x26).trans W1x9
    have W2x10 : st2.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x27).trans W1x10
    have W2x11 : st2.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x28).trans W1x11
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 12 3 .x20 24 204 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 205) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 12 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    have W3x7 : st3.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x24).trans W2x7
    have W3x8 : st3.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x25).trans W2x8
    have W3x9 : st3.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x26).trans W2x9
    have W3x10 : st3.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x27).trans W2x10
    have W3x11 : st3.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x28).trans W2x11
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 12 4 .x21 32 205 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 206) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 12 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    have W4x7 : st4.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x24).trans W3x7
    have W4x8 : st4.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x25).trans W3x8
    have W4x9 : st4.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x26).trans W3x9
    have W4x10 : st4.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x27).trans W3x10
    have W4x11 : st4.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x28).trans W3x11
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 12 5 .x22 40 206 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 207) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 12 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    have W5x7 : st5.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x24).trans W4x7
    have W5x8 : st5.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x25).trans W4x8
    have W5x9 : st5.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x26).trans W4x9
    have W5x10 : st5.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x27).trans W4x10
    have W5x11 : st5.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x28).trans W4x11
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 12 6 .x23 48 207 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 208) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 12 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    have W6x7 : st6.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x24).trans W5x7
    have W6x8 : st6.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x25).trans W5x8
    have W6x9 : st6.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x26).trans W5x9
    have W6x10 : st6.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x27).trans W5x10
    have W6x11 : st6.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x28).trans W5x11
    obtain ⟨st7, S7, PCrawS7, GR7, MS7⟩ :=
      store_step 12 7 .x24 56 208 (by omega) dims (by omega) access DRS6 rfl PCS6 rfl
    have PCS7 : st7.pc = word (4096 + 4 * 209) := PCrawS7
    have DRS7 : st7.getReg .x11 = word (destination 12 0) := (congrFun GR7 .x11).trans DRS6
    have O7x7 : st7.getMem (word (destination 12 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_pos rfl]; exact W6x7
    have O7x0 : st7.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x0
    have O7x1 : st7.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x1
    have O7x2 : st7.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x2
    have O7x3 : st7.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x3
    have O7x4 : st7.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x4
    have O7x5 : st7.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x5
    have O7x6 : st7.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x6
    have W7x8 : st7.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x25).trans W6x8
    have W7x9 : st7.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x26).trans W6x9
    have W7x10 : st7.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x27).trans W6x10
    have W7x11 : st7.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x28).trans W6x11
    obtain ⟨st8, S8, PCrawS8, GR8, MS8⟩ :=
      store_step 12 8 .x25 64 209 (by omega) dims (by omega) access DRS7 rfl PCS7 rfl
    have PCS8 : st8.pc = word (4096 + 4 * 210) := PCrawS8
    have DRS8 : st8.getReg .x11 = word (destination 12 0) := (congrFun GR8 .x11).trans DRS7
    have O8x8 : st8.getMem (word (destination 12 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_pos rfl]; exact W7x8
    have O8x0 : st8.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x0
    have O8x1 : st8.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x1
    have O8x2 : st8.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x2
    have O8x3 : st8.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x3
    have O8x4 : st8.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x4
    have O8x5 : st8.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x5
    have O8x6 : st8.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x6
    have O8x7 : st8.getMem (word (destination 12 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x7
    have W8x9 : st8.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x26).trans W7x9
    have W8x10 : st8.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x27).trans W7x10
    have W8x11 : st8.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x28).trans W7x11
    obtain ⟨st9, S9, PCrawS9, GR9, MS9⟩ :=
      store_step 12 9 .x26 72 210 (by omega) dims (by omega) access DRS8 rfl PCS8 rfl
    have PCS9 : st9.pc = word (4096 + 4 * 211) := PCrawS9
    have DRS9 : st9.getReg .x11 = word (destination 12 0) := (congrFun GR9 .x11).trans DRS8
    have O9x9 : st9.getMem (word (destination 12 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_pos rfl]; exact W8x9
    have O9x0 : st9.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x0
    have O9x1 : st9.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x1
    have O9x2 : st9.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x2
    have O9x3 : st9.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x3
    have O9x4 : st9.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x4
    have O9x5 : st9.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x5
    have O9x6 : st9.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x6
    have O9x7 : st9.getMem (word (destination 12 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x7
    have O9x8 : st9.getMem (word (destination 12 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x8
    have W9x10 : st9.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR9 .x27).trans W8x10
    have W9x11 : st9.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR9 .x28).trans W8x11
    obtain ⟨st10, S10, PCrawS10, GR10, MS10⟩ :=
      store_step 12 10 .x27 80 211 (by omega) dims (by omega) access DRS9 rfl PCS9 rfl
    have PCS10 : st10.pc = word (4096 + 4 * 212) := PCrawS10
    have DRS10 : st10.getReg .x11 = word (destination 12 0) := (congrFun GR10 .x11).trans DRS9
    have O10x10 : st10.getMem (word (destination 12 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_pos rfl]; exact W9x10
    have O10x0 : st10.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x0
    have O10x1 : st10.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x1
    have O10x2 : st10.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x2
    have O10x3 : st10.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x3
    have O10x4 : st10.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x4
    have O10x5 : st10.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x5
    have O10x6 : st10.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x6
    have O10x7 : st10.getMem (word (destination 12 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x7
    have O10x8 : st10.getMem (word (destination 12 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x8
    have O10x9 : st10.getMem (word (destination 12 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x9
    have W10x11 : st10.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR10 .x28).trans W9x11
    obtain ⟨st11, S11, PCrawS11, GR11, MS11⟩ :=
      store_step 12 11 .x28 88 212 (by omega) dims (by omega) access DRS10 rfl PCS10 rfl
    have PCS11 : st11.pc = word (4096 + 4 * 213) := PCrawS11
    have DRS11 : st11.getReg .x11 = word (destination 12 0) := (congrFun GR11 .x11).trans DRS10
    have O11x11 : st11.getMem (word (destination 12 11)) = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_pos rfl]; exact W10x11
    have O11x0 : st11.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x0
    have O11x1 : st11.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x1
    have O11x2 : st11.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x2
    have O11x3 : st11.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x3
    have O11x4 : st11.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x4
    have O11x5 : st11.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x5
    have O11x6 : st11.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x6
    have O11x7 : st11.getMem (word (destination 12 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x7
    have O11x8 : st11.getMem (word (destination 12 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x8
    have O11x9 : st11.getMem (word (destination 12 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x9
    have O11x10 : st11.getMem (word (destination 12 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x10
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 12 image S 3780691 1) 213 (by omega) PCS11 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 12 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x0
    have OUT1 : gfin.getMem (word (destination 12 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x1
    have OUT2 : gfin.getMem (word (destination 12 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x2
    have OUT3 : gfin.getMem (word (destination 12 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x3
    have OUT4 : gfin.getMem (word (destination 12 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x4
    have OUT5 : gfin.getMem (word (destination 12 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x5
    have OUT6 : gfin.getMem (word (destination 12 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x6
    have OUT7 : gfin.getMem (word (destination 12 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x7
    have OUT8 : gfin.getMem (word (destination 12 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x8
    have OUT9 : gfin.getMem (word (destination 12 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x9
    have OUT10 : gfin.getMem (word (destination 12 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x10
    have OUT11 : gfin.getMem (word (destination 12 11)) = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (MT _).trans O11x11
    have outs : ∀ i : Fin 12, gfin.getMem (word (destination 12 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
      · exact OUT7
      · exact OUT8
      · exact OUT9
      · exact OUT10
      · exact OUT11
    exact finish basis pos hn hp S gfin (((((((((((((((((((((((((((R1).thenDo R2).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo L7).thenDo L8).thenDo L9).thenDo L10).thenDo L11).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo S7).thenDo S8).thenDo S9).thenDo S10).thenDo S11).thenDo RT) ET H5 H10 outs input (by omega) (by omega)
  -- dimension k = 13: dispatch, then block K13 at image index 216
  · have dims : 13 ≤ 13 := by omega
    have access := copyAccess hn hp S
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have obase : riscvDimensionOutputBase p 13 = destination 13 0 := by
      simp [riscvDimensionOutputBase, inputBytes, iw, destination]
    have pc0 : (riscvDimensionInitial p image basis S 3780691 1).pc = word (4096 + 4 * 0) := rfl
    have sr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x10 = word DIMENSION_INPUT_BASE := rfl
    have dr0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x11 = word (destination 13 0) := congrArg word obase
    have cnt0 : (riscvDimensionInitial p image basis S 3780691 1).getReg .x12 = word 13 := rfl
    have in0 : ∀ i, (h : i < 13) → (riscvDimensionInitial p image basis S 3780691 1).getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h =>
      Starter.initial_firstColumn image basis hn hp S 3780691 1 ⟨i, h⟩
    obtain ⟨e1, R1, PC1, A1, B1, C1, M1⟩ :=
      dispatch_taken (dimensionRegions p 13 image S 3780691 1) (-13) 860 0 216 (by omega) pc0 cnt0 rfl rfl rfl rfl
    have sr_e1 : e1.getReg .x10 = word DIMENSION_INPUT_BASE := A1.trans sr0
    have dr_e1 : e1.getReg .x11 = word (destination 13 0) := B1.trans dr0
    have cnt_e1 : e1.getReg .x12 = word 13 := C1.trans cnt0
    have in_e1 : ∀ i, (h : i < 13) → e1.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (M1 _).trans (in0 i h)
    obtain ⟨ld0, L0, PCraw0, VR0, KR0, MR0⟩ :=
      load_step 13 0 .x17 (by decide) 8 216 (by omega) dims (by omega) access sr_e1 rfl PC1 rfl
    have PCL0 : ld0.pc = word (4096 + 4 * 217) := PCraw0
    have SRL0 : ld0.getReg .x10 = word DIMENSION_INPUT_BASE := (KR0 .x10 (by decide)).trans sr_e1
    have DRL0 : ld0.getReg .x11 = word (destination 13 0) := (KR0 .x11 (by decide)).trans dr_e1
    have INL0 : ∀ i, (h : i < 13) → ld0.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR0 _).trans (in_e1 i h)
    have VL0x0 : ld0.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := VR0.trans (in_e1 0 (by omega))
    obtain ⟨ld1, L1, PCraw1, VR1, KR1, MR1⟩ :=
      load_step 13 1 .x18 (by decide) 112 217 (by omega) dims (by omega) access SRL0 rfl PCL0 rfl
    have PCL1 : ld1.pc = word (4096 + 4 * 218) := PCraw1
    have SRL1 : ld1.getReg .x10 = word DIMENSION_INPUT_BASE := (KR1 .x10 (by decide)).trans SRL0
    have DRL1 : ld1.getReg .x11 = word (destination 13 0) := (KR1 .x11 (by decide)).trans DRL0
    have INL1 : ∀ i, (h : i < 13) → ld1.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR1 _).trans (INL0 i h)
    have VL1x1 : ld1.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := VR1.trans (INL0 1 (by omega))
    have VL1x0 : ld1.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR1 .x17 (by decide)).trans VL0x0
    obtain ⟨ld2, L2, PCraw2, VR2, KR2, MR2⟩ :=
      load_step 13 2 .x19 (by decide) 216 218 (by omega) dims (by omega) access SRL1 rfl PCL1 rfl
    have PCL2 : ld2.pc = word (4096 + 4 * 219) := PCraw2
    have SRL2 : ld2.getReg .x10 = word DIMENSION_INPUT_BASE := (KR2 .x10 (by decide)).trans SRL1
    have DRL2 : ld2.getReg .x11 = word (destination 13 0) := (KR2 .x11 (by decide)).trans DRL1
    have INL2 : ∀ i, (h : i < 13) → ld2.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR2 _).trans (INL1 i h)
    have VL2x2 : ld2.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := VR2.trans (INL1 2 (by omega))
    have VL2x0 : ld2.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR2 .x17 (by decide)).trans VL1x0
    have VL2x1 : ld2.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR2 .x18 (by decide)).trans VL1x1
    obtain ⟨ld3, L3, PCraw3, VR3, KR3, MR3⟩ :=
      load_step 13 3 .x20 (by decide) 320 219 (by omega) dims (by omega) access SRL2 rfl PCL2 rfl
    have PCL3 : ld3.pc = word (4096 + 4 * 220) := PCraw3
    have SRL3 : ld3.getReg .x10 = word DIMENSION_INPUT_BASE := (KR3 .x10 (by decide)).trans SRL2
    have DRL3 : ld3.getReg .x11 = word (destination 13 0) := (KR3 .x11 (by decide)).trans DRL2
    have INL3 : ∀ i, (h : i < 13) → ld3.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR3 _).trans (INL2 i h)
    have VL3x3 : ld3.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := VR3.trans (INL2 3 (by omega))
    have VL3x0 : ld3.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR3 .x17 (by decide)).trans VL2x0
    have VL3x1 : ld3.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR3 .x18 (by decide)).trans VL2x1
    have VL3x2 : ld3.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR3 .x19 (by decide)).trans VL2x2
    obtain ⟨ld4, L4, PCraw4, VR4, KR4, MR4⟩ :=
      load_step 13 4 .x21 (by decide) 424 220 (by omega) dims (by omega) access SRL3 rfl PCL3 rfl
    have PCL4 : ld4.pc = word (4096 + 4 * 221) := PCraw4
    have SRL4 : ld4.getReg .x10 = word DIMENSION_INPUT_BASE := (KR4 .x10 (by decide)).trans SRL3
    have DRL4 : ld4.getReg .x11 = word (destination 13 0) := (KR4 .x11 (by decide)).trans DRL3
    have INL4 : ∀ i, (h : i < 13) → ld4.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR4 _).trans (INL3 i h)
    have VL4x4 : ld4.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := VR4.trans (INL3 4 (by omega))
    have VL4x0 : ld4.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR4 .x17 (by decide)).trans VL3x0
    have VL4x1 : ld4.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR4 .x18 (by decide)).trans VL3x1
    have VL4x2 : ld4.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR4 .x19 (by decide)).trans VL3x2
    have VL4x3 : ld4.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR4 .x20 (by decide)).trans VL3x3
    obtain ⟨ld5, L5, PCraw5, VR5, KR5, MR5⟩ :=
      load_step 13 5 .x22 (by decide) 528 221 (by omega) dims (by omega) access SRL4 rfl PCL4 rfl
    have PCL5 : ld5.pc = word (4096 + 4 * 222) := PCraw5
    have SRL5 : ld5.getReg .x10 = word DIMENSION_INPUT_BASE := (KR5 .x10 (by decide)).trans SRL4
    have DRL5 : ld5.getReg .x11 = word (destination 13 0) := (KR5 .x11 (by decide)).trans DRL4
    have INL5 : ∀ i, (h : i < 13) → ld5.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR5 _).trans (INL4 i h)
    have VL5x5 : ld5.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := VR5.trans (INL4 5 (by omega))
    have VL5x0 : ld5.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR5 .x17 (by decide)).trans VL4x0
    have VL5x1 : ld5.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR5 .x18 (by decide)).trans VL4x1
    have VL5x2 : ld5.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR5 .x19 (by decide)).trans VL4x2
    have VL5x3 : ld5.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR5 .x20 (by decide)).trans VL4x3
    have VL5x4 : ld5.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR5 .x21 (by decide)).trans VL4x4
    obtain ⟨ld6, L6, PCraw6, VR6, KR6, MR6⟩ :=
      load_step 13 6 .x23 (by decide) 632 222 (by omega) dims (by omega) access SRL5 rfl PCL5 rfl
    have PCL6 : ld6.pc = word (4096 + 4 * 223) := PCraw6
    have SRL6 : ld6.getReg .x10 = word DIMENSION_INPUT_BASE := (KR6 .x10 (by decide)).trans SRL5
    have DRL6 : ld6.getReg .x11 = word (destination 13 0) := (KR6 .x11 (by decide)).trans DRL5
    have INL6 : ∀ i, (h : i < 13) → ld6.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR6 _).trans (INL5 i h)
    have VL6x6 : ld6.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := VR6.trans (INL5 6 (by omega))
    have VL6x0 : ld6.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR6 .x17 (by decide)).trans VL5x0
    have VL6x1 : ld6.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR6 .x18 (by decide)).trans VL5x1
    have VL6x2 : ld6.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR6 .x19 (by decide)).trans VL5x2
    have VL6x3 : ld6.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR6 .x20 (by decide)).trans VL5x3
    have VL6x4 : ld6.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR6 .x21 (by decide)).trans VL5x4
    have VL6x5 : ld6.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR6 .x22 (by decide)).trans VL5x5
    obtain ⟨ld7, L7, PCraw7, VR7, KR7, MR7⟩ :=
      load_step 13 7 .x24 (by decide) 736 223 (by omega) dims (by omega) access SRL6 rfl PCL6 rfl
    have PCL7 : ld7.pc = word (4096 + 4 * 224) := PCraw7
    have SRL7 : ld7.getReg .x10 = word DIMENSION_INPUT_BASE := (KR7 .x10 (by decide)).trans SRL6
    have DRL7 : ld7.getReg .x11 = word (destination 13 0) := (KR7 .x11 (by decide)).trans DRL6
    have INL7 : ∀ i, (h : i < 13) → ld7.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR7 _).trans (INL6 i h)
    have VL7x7 : ld7.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := VR7.trans (INL6 7 (by omega))
    have VL7x0 : ld7.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR7 .x17 (by decide)).trans VL6x0
    have VL7x1 : ld7.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR7 .x18 (by decide)).trans VL6x1
    have VL7x2 : ld7.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR7 .x19 (by decide)).trans VL6x2
    have VL7x3 : ld7.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR7 .x20 (by decide)).trans VL6x3
    have VL7x4 : ld7.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR7 .x21 (by decide)).trans VL6x4
    have VL7x5 : ld7.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR7 .x22 (by decide)).trans VL6x5
    have VL7x6 : ld7.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR7 .x23 (by decide)).trans VL6x6
    obtain ⟨ld8, L8, PCraw8, VR8, KR8, MR8⟩ :=
      load_step 13 8 .x25 (by decide) 840 224 (by omega) dims (by omega) access SRL7 rfl PCL7 rfl
    have PCL8 : ld8.pc = word (4096 + 4 * 225) := PCraw8
    have SRL8 : ld8.getReg .x10 = word DIMENSION_INPUT_BASE := (KR8 .x10 (by decide)).trans SRL7
    have DRL8 : ld8.getReg .x11 = word (destination 13 0) := (KR8 .x11 (by decide)).trans DRL7
    have INL8 : ∀ i, (h : i < 13) → ld8.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR8 _).trans (INL7 i h)
    have VL8x8 : ld8.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := VR8.trans (INL7 8 (by omega))
    have VL8x0 : ld8.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR8 .x17 (by decide)).trans VL7x0
    have VL8x1 : ld8.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR8 .x18 (by decide)).trans VL7x1
    have VL8x2 : ld8.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR8 .x19 (by decide)).trans VL7x2
    have VL8x3 : ld8.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR8 .x20 (by decide)).trans VL7x3
    have VL8x4 : ld8.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR8 .x21 (by decide)).trans VL7x4
    have VL8x5 : ld8.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR8 .x22 (by decide)).trans VL7x5
    have VL8x6 : ld8.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR8 .x23 (by decide)).trans VL7x6
    have VL8x7 : ld8.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR8 .x24 (by decide)).trans VL7x7
    obtain ⟨ld9, L9, PCraw9, VR9, KR9, MR9⟩ :=
      load_step 13 9 .x26 (by decide) 944 225 (by omega) dims (by omega) access SRL8 rfl PCL8 rfl
    have PCL9 : ld9.pc = word (4096 + 4 * 226) := PCraw9
    have SRL9 : ld9.getReg .x10 = word DIMENSION_INPUT_BASE := (KR9 .x10 (by decide)).trans SRL8
    have DRL9 : ld9.getReg .x11 = word (destination 13 0) := (KR9 .x11 (by decide)).trans DRL8
    have INL9 : ∀ i, (h : i < 13) → ld9.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR9 _).trans (INL8 i h)
    have VL9x9 : ld9.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := VR9.trans (INL8 9 (by omega))
    have VL9x0 : ld9.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR9 .x17 (by decide)).trans VL8x0
    have VL9x1 : ld9.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR9 .x18 (by decide)).trans VL8x1
    have VL9x2 : ld9.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR9 .x19 (by decide)).trans VL8x2
    have VL9x3 : ld9.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR9 .x20 (by decide)).trans VL8x3
    have VL9x4 : ld9.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR9 .x21 (by decide)).trans VL8x4
    have VL9x5 : ld9.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR9 .x22 (by decide)).trans VL8x5
    have VL9x6 : ld9.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR9 .x23 (by decide)).trans VL8x6
    have VL9x7 : ld9.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR9 .x24 (by decide)).trans VL8x7
    have VL9x8 : ld9.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR9 .x25 (by decide)).trans VL8x8
    obtain ⟨ld10, L10, PCraw10, VR10, KR10, MR10⟩ :=
      load_step 13 10 .x27 (by decide) 1048 226 (by omega) dims (by omega) access SRL9 rfl PCL9 rfl
    have PCL10 : ld10.pc = word (4096 + 4 * 227) := PCraw10
    have SRL10 : ld10.getReg .x10 = word DIMENSION_INPUT_BASE := (KR10 .x10 (by decide)).trans SRL9
    have DRL10 : ld10.getReg .x11 = word (destination 13 0) := (KR10 .x11 (by decide)).trans DRL9
    have INL10 : ∀ i, (h : i < 13) → ld10.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR10 _).trans (INL9 i h)
    have VL10x10 : ld10.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := VR10.trans (INL9 10 (by omega))
    have VL10x0 : ld10.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR10 .x17 (by decide)).trans VL9x0
    have VL10x1 : ld10.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR10 .x18 (by decide)).trans VL9x1
    have VL10x2 : ld10.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR10 .x19 (by decide)).trans VL9x2
    have VL10x3 : ld10.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR10 .x20 (by decide)).trans VL9x3
    have VL10x4 : ld10.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR10 .x21 (by decide)).trans VL9x4
    have VL10x5 : ld10.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR10 .x22 (by decide)).trans VL9x5
    have VL10x6 : ld10.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR10 .x23 (by decide)).trans VL9x6
    have VL10x7 : ld10.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR10 .x24 (by decide)).trans VL9x7
    have VL10x8 : ld10.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR10 .x25 (by decide)).trans VL9x8
    have VL10x9 : ld10.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (KR10 .x26 (by decide)).trans VL9x9
    obtain ⟨ld11, L11, PCraw11, VR11, KR11, MR11⟩ :=
      load_step 13 11 .x28 (by decide) 1152 227 (by omega) dims (by omega) access SRL10 rfl PCL10 rfl
    have PCL11 : ld11.pc = word (4096 + 4 * 228) := PCraw11
    have SRL11 : ld11.getReg .x10 = word DIMENSION_INPUT_BASE := (KR11 .x10 (by decide)).trans SRL10
    have DRL11 : ld11.getReg .x11 = word (destination 13 0) := (KR11 .x11 (by decide)).trans DRL10
    have INL11 : ∀ i, (h : i < 13) → ld11.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR11 _).trans (INL10 i h)
    have VL11x11 : ld11.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := VR11.trans (INL10 11 (by omega))
    have VL11x0 : ld11.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR11 .x17 (by decide)).trans VL10x0
    have VL11x1 : ld11.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR11 .x18 (by decide)).trans VL10x1
    have VL11x2 : ld11.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR11 .x19 (by decide)).trans VL10x2
    have VL11x3 : ld11.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR11 .x20 (by decide)).trans VL10x3
    have VL11x4 : ld11.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR11 .x21 (by decide)).trans VL10x4
    have VL11x5 : ld11.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR11 .x22 (by decide)).trans VL10x5
    have VL11x6 : ld11.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR11 .x23 (by decide)).trans VL10x6
    have VL11x7 : ld11.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR11 .x24 (by decide)).trans VL10x7
    have VL11x8 : ld11.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR11 .x25 (by decide)).trans VL10x8
    have VL11x9 : ld11.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (KR11 .x26 (by decide)).trans VL10x9
    have VL11x10 : ld11.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (KR11 .x27 (by decide)).trans VL10x10
    obtain ⟨ld12, L12, PCraw12, VR12, KR12, MR12⟩ :=
      load_step 13 12 .x29 (by decide) 1256 228 (by omega) dims (by omega) access SRL11 rfl PCL11 rfl
    have PCL12 : ld12.pc = word (4096 + 4 * 229) := PCraw12
    have SRL12 : ld12.getReg .x10 = word DIMENSION_INPUT_BASE := (KR12 .x10 (by decide)).trans SRL11
    have DRL12 : ld12.getReg .x11 = word (destination 13 0) := (KR12 .x11 (by decide)).trans DRL11
    have INL12 : ∀ i, (h : i < 13) → ld12.getMem (word (source 13 i)) = BitVec.ofInt 64 (basis ⟨i, h⟩ ⟨0, pos⟩) := fun i h => (MR12 _).trans (INL11 i h)
    have VL12x12 : ld12.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := VR12.trans (INL11 12 (by omega))
    have VL12x0 : ld12.getReg .x17 = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (KR12 .x17 (by decide)).trans VL11x0
    have VL12x1 : ld12.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (KR12 .x18 (by decide)).trans VL11x1
    have VL12x2 : ld12.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (KR12 .x19 (by decide)).trans VL11x2
    have VL12x3 : ld12.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (KR12 .x20 (by decide)).trans VL11x3
    have VL12x4 : ld12.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (KR12 .x21 (by decide)).trans VL11x4
    have VL12x5 : ld12.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (KR12 .x22 (by decide)).trans VL11x5
    have VL12x6 : ld12.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (KR12 .x23 (by decide)).trans VL11x6
    have VL12x7 : ld12.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (KR12 .x24 (by decide)).trans VL11x7
    have VL12x8 : ld12.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (KR12 .x25 (by decide)).trans VL11x8
    have VL12x9 : ld12.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (KR12 .x26 (by decide)).trans VL11x9
    have VL12x10 : ld12.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (KR12 .x27 (by decide)).trans VL11x10
    have VL12x11 : ld12.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (KR12 .x28 (by decide)).trans VL11x11
    obtain ⟨st0, S0, PCrawS0, GR0, MS0⟩ :=
      store_step 13 0 .x17 0 229 (by omega) dims (by omega) access DRL12 rfl PCL12 rfl
    have PCS0 : st0.pc = word (4096 + 4 * 230) := PCrawS0
    have DRS0 : st0.getReg .x11 = word (destination 13 0) := (congrFun GR0 .x11).trans DRL12
    have O0x0 : st0.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS0, if_pos rfl]; exact VL12x0
    have W0x1 : st0.getReg .x18 = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x18).trans VL12x1
    have W0x2 : st0.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x19).trans VL12x2
    have W0x3 : st0.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x20).trans VL12x3
    have W0x4 : st0.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x21).trans VL12x4
    have W0x5 : st0.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x22).trans VL12x5
    have W0x6 : st0.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x23).trans VL12x6
    have W0x7 : st0.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x24).trans VL12x7
    have W0x8 : st0.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x25).trans VL12x8
    have W0x9 : st0.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x26).trans VL12x9
    have W0x10 : st0.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x27).trans VL12x10
    have W0x11 : st0.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x28).trans VL12x11
    have W0x12 : st0.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR0 .x29).trans VL12x12
    obtain ⟨st1, S1, PCrawS1, GR1, MS1⟩ :=
      store_step 13 1 .x18 8 230 (by omega) dims (by omega) access DRS0 rfl PCS0 rfl
    have PCS1 : st1.pc = word (4096 + 4 * 231) := PCrawS1
    have DRS1 : st1.getReg .x11 = word (destination 13 0) := (congrFun GR1 .x11).trans DRS0
    have O1x1 : st1.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_pos rfl]; exact W0x1
    have O1x0 : st1.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS1, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O0x0
    have W1x2 : st1.getReg .x19 = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x19).trans W0x2
    have W1x3 : st1.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x20).trans W0x3
    have W1x4 : st1.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x21).trans W0x4
    have W1x5 : st1.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x22).trans W0x5
    have W1x6 : st1.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x23).trans W0x6
    have W1x7 : st1.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x24).trans W0x7
    have W1x8 : st1.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x25).trans W0x8
    have W1x9 : st1.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x26).trans W0x9
    have W1x10 : st1.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x27).trans W0x10
    have W1x11 : st1.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x28).trans W0x11
    have W1x12 : st1.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR1 .x29).trans W0x12
    obtain ⟨st2, S2, PCrawS2, GR2, MS2⟩ :=
      store_step 13 2 .x19 16 231 (by omega) dims (by omega) access DRS1 rfl PCS1 rfl
    have PCS2 : st2.pc = word (4096 + 4 * 232) := PCrawS2
    have DRS2 : st2.getReg .x11 = word (destination 13 0) := (congrFun GR2 .x11).trans DRS1
    have O2x2 : st2.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_pos rfl]; exact W1x2
    have O2x0 : st2.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x0
    have O2x1 : st2.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS2, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O1x1
    have W2x3 : st2.getReg .x20 = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x20).trans W1x3
    have W2x4 : st2.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x21).trans W1x4
    have W2x5 : st2.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x22).trans W1x5
    have W2x6 : st2.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x23).trans W1x6
    have W2x7 : st2.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x24).trans W1x7
    have W2x8 : st2.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x25).trans W1x8
    have W2x9 : st2.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x26).trans W1x9
    have W2x10 : st2.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x27).trans W1x10
    have W2x11 : st2.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x28).trans W1x11
    have W2x12 : st2.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR2 .x29).trans W1x12
    obtain ⟨st3, S3, PCrawS3, GR3, MS3⟩ :=
      store_step 13 3 .x20 24 232 (by omega) dims (by omega) access DRS2 rfl PCS2 rfl
    have PCS3 : st3.pc = word (4096 + 4 * 233) := PCrawS3
    have DRS3 : st3.getReg .x11 = word (destination 13 0) := (congrFun GR3 .x11).trans DRS2
    have O3x3 : st3.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_pos rfl]; exact W2x3
    have O3x0 : st3.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x0
    have O3x1 : st3.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x1
    have O3x2 : st3.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS3, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O2x2
    have W3x4 : st3.getReg .x21 = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x21).trans W2x4
    have W3x5 : st3.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x22).trans W2x5
    have W3x6 : st3.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x23).trans W2x6
    have W3x7 : st3.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x24).trans W2x7
    have W3x8 : st3.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x25).trans W2x8
    have W3x9 : st3.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x26).trans W2x9
    have W3x10 : st3.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x27).trans W2x10
    have W3x11 : st3.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x28).trans W2x11
    have W3x12 : st3.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR3 .x29).trans W2x12
    obtain ⟨st4, S4, PCrawS4, GR4, MS4⟩ :=
      store_step 13 4 .x21 32 233 (by omega) dims (by omega) access DRS3 rfl PCS3 rfl
    have PCS4 : st4.pc = word (4096 + 4 * 234) := PCrawS4
    have DRS4 : st4.getReg .x11 = word (destination 13 0) := (congrFun GR4 .x11).trans DRS3
    have O4x4 : st4.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_pos rfl]; exact W3x4
    have O4x0 : st4.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x0
    have O4x1 : st4.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x1
    have O4x2 : st4.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x2
    have O4x3 : st4.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS4, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O3x3
    have W4x5 : st4.getReg .x22 = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x22).trans W3x5
    have W4x6 : st4.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x23).trans W3x6
    have W4x7 : st4.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x24).trans W3x7
    have W4x8 : st4.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x25).trans W3x8
    have W4x9 : st4.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x26).trans W3x9
    have W4x10 : st4.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x27).trans W3x10
    have W4x11 : st4.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x28).trans W3x11
    have W4x12 : st4.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR4 .x29).trans W3x12
    obtain ⟨st5, S5, PCrawS5, GR5, MS5⟩ :=
      store_step 13 5 .x22 40 234 (by omega) dims (by omega) access DRS4 rfl PCS4 rfl
    have PCS5 : st5.pc = word (4096 + 4 * 235) := PCrawS5
    have DRS5 : st5.getReg .x11 = word (destination 13 0) := (congrFun GR5 .x11).trans DRS4
    have O5x5 : st5.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_pos rfl]; exact W4x5
    have O5x0 : st5.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x0
    have O5x1 : st5.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x1
    have O5x2 : st5.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x2
    have O5x3 : st5.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x3
    have O5x4 : st5.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS5, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O4x4
    have W5x6 : st5.getReg .x23 = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x23).trans W4x6
    have W5x7 : st5.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x24).trans W4x7
    have W5x8 : st5.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x25).trans W4x8
    have W5x9 : st5.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x26).trans W4x9
    have W5x10 : st5.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x27).trans W4x10
    have W5x11 : st5.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x28).trans W4x11
    have W5x12 : st5.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR5 .x29).trans W4x12
    obtain ⟨st6, S6, PCrawS6, GR6, MS6⟩ :=
      store_step 13 6 .x23 48 235 (by omega) dims (by omega) access DRS5 rfl PCS5 rfl
    have PCS6 : st6.pc = word (4096 + 4 * 236) := PCrawS6
    have DRS6 : st6.getReg .x11 = word (destination 13 0) := (congrFun GR6 .x11).trans DRS5
    have O6x6 : st6.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_pos rfl]; exact W5x6
    have O6x0 : st6.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x0
    have O6x1 : st6.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x1
    have O6x2 : st6.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x2
    have O6x3 : st6.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x3
    have O6x4 : st6.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x4
    have O6x5 : st6.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS6, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O5x5
    have W6x7 : st6.getReg .x24 = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x24).trans W5x7
    have W6x8 : st6.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x25).trans W5x8
    have W6x9 : st6.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x26).trans W5x9
    have W6x10 : st6.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x27).trans W5x10
    have W6x11 : st6.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x28).trans W5x11
    have W6x12 : st6.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR6 .x29).trans W5x12
    obtain ⟨st7, S7, PCrawS7, GR7, MS7⟩ :=
      store_step 13 7 .x24 56 236 (by omega) dims (by omega) access DRS6 rfl PCS6 rfl
    have PCS7 : st7.pc = word (4096 + 4 * 237) := PCrawS7
    have DRS7 : st7.getReg .x11 = word (destination 13 0) := (congrFun GR7 .x11).trans DRS6
    have O7x7 : st7.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_pos rfl]; exact W6x7
    have O7x0 : st7.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x0
    have O7x1 : st7.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x1
    have O7x2 : st7.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x2
    have O7x3 : st7.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x3
    have O7x4 : st7.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x4
    have O7x5 : st7.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x5
    have O7x6 : st7.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS7, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O6x6
    have W7x8 : st7.getReg .x25 = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x25).trans W6x8
    have W7x9 : st7.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x26).trans W6x9
    have W7x10 : st7.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x27).trans W6x10
    have W7x11 : st7.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x28).trans W6x11
    have W7x12 : st7.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR7 .x29).trans W6x12
    obtain ⟨st8, S8, PCrawS8, GR8, MS8⟩ :=
      store_step 13 8 .x25 64 237 (by omega) dims (by omega) access DRS7 rfl PCS7 rfl
    have PCS8 : st8.pc = word (4096 + 4 * 238) := PCrawS8
    have DRS8 : st8.getReg .x11 = word (destination 13 0) := (congrFun GR8 .x11).trans DRS7
    have O8x8 : st8.getMem (word (destination 13 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_pos rfl]; exact W7x8
    have O8x0 : st8.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x0
    have O8x1 : st8.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x1
    have O8x2 : st8.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x2
    have O8x3 : st8.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x3
    have O8x4 : st8.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x4
    have O8x5 : st8.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x5
    have O8x6 : st8.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x6
    have O8x7 : st8.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS8, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O7x7
    have W8x9 : st8.getReg .x26 = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x26).trans W7x9
    have W8x10 : st8.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x27).trans W7x10
    have W8x11 : st8.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x28).trans W7x11
    have W8x12 : st8.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR8 .x29).trans W7x12
    obtain ⟨st9, S9, PCrawS9, GR9, MS9⟩ :=
      store_step 13 9 .x26 72 238 (by omega) dims (by omega) access DRS8 rfl PCS8 rfl
    have PCS9 : st9.pc = word (4096 + 4 * 239) := PCrawS9
    have DRS9 : st9.getReg .x11 = word (destination 13 0) := (congrFun GR9 .x11).trans DRS8
    have O9x9 : st9.getMem (word (destination 13 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_pos rfl]; exact W8x9
    have O9x0 : st9.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x0
    have O9x1 : st9.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x1
    have O9x2 : st9.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x2
    have O9x3 : st9.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x3
    have O9x4 : st9.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x4
    have O9x5 : st9.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x5
    have O9x6 : st9.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x6
    have O9x7 : st9.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x7
    have O9x8 : st9.getMem (word (destination 13 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS9, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O8x8
    have W9x10 : st9.getReg .x27 = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (congrFun GR9 .x27).trans W8x10
    have W9x11 : st9.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR9 .x28).trans W8x11
    have W9x12 : st9.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR9 .x29).trans W8x12
    obtain ⟨st10, S10, PCrawS10, GR10, MS10⟩ :=
      store_step 13 10 .x27 80 239 (by omega) dims (by omega) access DRS9 rfl PCS9 rfl
    have PCS10 : st10.pc = word (4096 + 4 * 240) := PCrawS10
    have DRS10 : st10.getReg .x11 = word (destination 13 0) := (congrFun GR10 .x11).trans DRS9
    have O10x10 : st10.getMem (word (destination 13 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_pos rfl]; exact W9x10
    have O10x0 : st10.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x0
    have O10x1 : st10.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x1
    have O10x2 : st10.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x2
    have O10x3 : st10.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x3
    have O10x4 : st10.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x4
    have O10x5 : st10.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x5
    have O10x6 : st10.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x6
    have O10x7 : st10.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x7
    have O10x8 : st10.getMem (word (destination 13 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x8
    have O10x9 : st10.getMem (word (destination 13 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS10, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O9x9
    have W10x11 : st10.getReg .x28 = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (congrFun GR10 .x28).trans W9x11
    have W10x12 : st10.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR10 .x29).trans W9x12
    obtain ⟨st11, S11, PCrawS11, GR11, MS11⟩ :=
      store_step 13 11 .x28 88 240 (by omega) dims (by omega) access DRS10 rfl PCS10 rfl
    have PCS11 : st11.pc = word (4096 + 4 * 241) := PCrawS11
    have DRS11 : st11.getReg .x11 = word (destination 13 0) := (congrFun GR11 .x11).trans DRS10
    have O11x11 : st11.getMem (word (destination 13 11)) = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_pos rfl]; exact W10x11
    have O11x0 : st11.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x0
    have O11x1 : st11.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x1
    have O11x2 : st11.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x2
    have O11x3 : st11.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x3
    have O11x4 : st11.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x4
    have O11x5 : st11.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x5
    have O11x6 : st11.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x6
    have O11x7 : st11.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x7
    have O11x8 : st11.getMem (word (destination 13 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x8
    have O11x9 : st11.getMem (word (destination 13 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x9
    have O11x10 : st11.getMem (word (destination 13 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := by
      rw [MS11, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O10x10
    have W11x12 : st11.getReg .x29 = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (congrFun GR11 .x29).trans W10x12
    obtain ⟨st12, S12, PCrawS12, GR12, MS12⟩ :=
      store_step 13 12 .x29 96 241 (by omega) dims (by omega) access DRS11 rfl PCS11 rfl
    have PCS12 : st12.pc = word (4096 + 4 * 242) := PCrawS12
    have DRS12 : st12.getReg .x11 = word (destination 13 0) := (congrFun GR12 .x11).trans DRS11
    have O12x12 : st12.getMem (word (destination 13 12)) = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_pos rfl]; exact W11x12
    have O12x0 : st12.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x0
    have O12x1 : st12.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x1
    have O12x2 : st12.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x2
    have O12x3 : st12.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x3
    have O12x4 : st12.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x4
    have O12x5 : st12.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x5
    have O12x6 : st12.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x6
    have O12x7 : st12.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x7
    have O12x8 : st12.getMem (word (destination 13 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x8
    have O12x9 : st12.getMem (word (destination 13 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x9
    have O12x10 : st12.getMem (word (destination 13 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x10
    have O12x11 : st12.getMem (word (destination 13 11)) = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := by
      rw [MS12, if_neg (dest_ne dims (by omega) (by omega) (by omega))]
      exact O11x11
    obtain ⟨gfin, RT, ET, H5, H10, MT⟩ :=
      tail_step (dimensionRegions p 13 image S 3780691 1) 242 (by omega) PCS12 rfl rfl rfl
    have OUT0 : gfin.getMem (word (destination 13 0)) = BitVec.ofInt 64 (basis ⟨0, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x0
    have OUT1 : gfin.getMem (word (destination 13 1)) = BitVec.ofInt 64 (basis ⟨1, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x1
    have OUT2 : gfin.getMem (word (destination 13 2)) = BitVec.ofInt 64 (basis ⟨2, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x2
    have OUT3 : gfin.getMem (word (destination 13 3)) = BitVec.ofInt 64 (basis ⟨3, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x3
    have OUT4 : gfin.getMem (word (destination 13 4)) = BitVec.ofInt 64 (basis ⟨4, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x4
    have OUT5 : gfin.getMem (word (destination 13 5)) = BitVec.ofInt 64 (basis ⟨5, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x5
    have OUT6 : gfin.getMem (word (destination 13 6)) = BitVec.ofInt 64 (basis ⟨6, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x6
    have OUT7 : gfin.getMem (word (destination 13 7)) = BitVec.ofInt 64 (basis ⟨7, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x7
    have OUT8 : gfin.getMem (word (destination 13 8)) = BitVec.ofInt 64 (basis ⟨8, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x8
    have OUT9 : gfin.getMem (word (destination 13 9)) = BitVec.ofInt 64 (basis ⟨9, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x9
    have OUT10 : gfin.getMem (word (destination 13 10)) = BitVec.ofInt 64 (basis ⟨10, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x10
    have OUT11 : gfin.getMem (word (destination 13 11)) = BitVec.ofInt 64 (basis ⟨11, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x11
    have OUT12 : gfin.getMem (word (destination 13 12)) = BitVec.ofInt 64 (basis ⟨12, by omega⟩ ⟨0, pos⟩) := (MT _).trans O12x12
    have outs : ∀ i : Fin 13, gfin.getMem (word (destination 13 i.val)) = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
      intro i
      fin_cases i
      · exact OUT0
      · exact OUT1
      · exact OUT2
      · exact OUT3
      · exact OUT4
      · exact OUT5
      · exact OUT6
      · exact OUT7
      · exact OUT8
      · exact OUT9
      · exact OUT10
      · exact OUT11
      · exact OUT12
    exact finish basis pos hn hp S gfin ((((((((((((((((((((((((((((R1).thenDo L0).thenDo L1).thenDo L2).thenDo L3).thenDo L4).thenDo L5).thenDo L6).thenDo L7).thenDo L8).thenDo L9).thenDo L10).thenDo L11).thenDo L12).thenDo S0).thenDo S1).thenDo S2).thenDo S3).thenDo S4).thenDo S5).thenDo S6).thenDo S7).thenDo S8).thenDo S9).thenDo S10).thenDo S11).thenDo S12).thenDo RT) ET H5 H10 outs input (by omega) (by omega)

end HermiteSVP.FirstColumnCopy
