import Submission.RiscvHoare

/-!
# `StepLib` — integer-transport Hoare steps for straight-line RV64IM

`RiscvHoare.Reaches` tracks *control*: which code slot the machine is parked at,
how many instructions it retired and what they cost. It says nothing about the
*values* in the register file, so a payload proof still has to unfold
`execInstrBr` by hand — and a 593-instruction image nests `execInstrBr` 593 deep,
which is exactly the `whnf` blow-up that makes naive unrolling impossible.

`Running` closes that gap. It bundles `Reaches` with

* `regs`, an **abstract integer snapshot** `f : Reg → Int` of the register file, and
* `mems`, the exact memory contents `m : Word → Word`,

so one emitted line advances control *and* values together, and the emitted
proof never asks for `getReg` of a deeply nested state.

## Why the transport is almost free

`BitVec.ofInt 64` is a ring homomorphism onto `ZMod (2^64)`: `ofInt_add`,
`ofInt_mul` and `ofInt_neg` hold **unconditionally**. So `ADD`, `SUB`, `MUL`,
`ADDI`, `SLLI` and `LUI` carry exact `Int` values with *no* overflow side
condition — the machine's wraparound is already the arithmetic of the snapshot.

Bounds are needed at exactly three places, and the combinators below make that
explicit in their hypotheses:

* `srai` — an arithmetic shift is floor division only inside `[-2^63, 2^63)`,
* `bltFall` / `bltTake` — a signed compare agrees with `<` only inside that range,
* the final store, whose `BitVec.toInt` must round-trip.

This file is dimension- and program-agnostic: Wave 5 can point it at dim-6,
dim-7 and dim-8 images unchanged.
-/

namespace HermiteSVP.StepLib

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare MachineState

/-- The 64-bit image of a known integer. -/
abbrev iw (v : Int) : Word := BitVec.ofInt 64 v

/-! ## Integer snapshots of the register file -/

/-- Point update of a register snapshot. -/
def upd (f : Reg → Int) (rd : Reg) (v : Int) : Reg → Int :=
  fun r => if r = rd then v else f r

@[simp] theorem upd_same (f : Reg → Int) (rd : Reg) (v : Int) : upd f rd v rd = v := by
  simp [upd]

theorem upd_ne (f : Reg → Int) {rd r : Reg} (v : Int) (h : r ≠ rd) : upd f rd v r = f r := by
  simp [upd, h]

/-- Reading any register after an ALU write. Correct at `r = .x0` too, because
`rd ≠ .x0` forces the `else` branch there and `getReg .x0` is `0` on both sides. -/
theorem getReg_aluWrite {s : State} {rd r : Reg} {v pc : Word} (hrd : rd ≠ .x0) :
    ((s.setReg rd v).setPC pc).getReg r = if r = rd then v else s.getReg r := by
  rw [Hoare.getReg_setPC]
  by_cases h : r = rd
  · subst h
    rw [if_pos rfl]
    exact getReg_setReg_eq hrd
  · rw [if_neg h]
    exact getReg_setReg_ne s rd r v (Ne.symm h)

/-! ## `BitVec.ofInt` is a ring hom — the unconditional rewrites -/

theorem iw_add (x y : Int) : iw x + iw y = iw (x + y) := (BitVec.ofInt_add x y).symm

theorem iw_mul (x y : Int) : iw x * iw y = iw (x * y) := (BitVec.ofInt_mul x y).symm

theorem iw_sub (x y : Int) : iw x - iw y = iw (x - y) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, iw_add, Int.sub_eq_add_neg]

theorem iw_twoPow (n : Nat) : (BitVec.twoPow 64 n : Word) = iw ((2 : Int) ^ n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow]
  show _ = (BitVec.ofInt 64 ((2 : Int) ^ n)).toNat
  rw [show ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) by push_cast; ring,
    BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem iw_shiftLeft (x : Int) (n : Nat) : iw x <<< n = iw (x * 2 ^ n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, iw_twoPow, iw_mul]

/-! ## The bounded rewrites -/

/-- A snapshot value inside the signed 64-bit range reads back exactly. -/
theorem toInt_iw {x : Int} (lo : -(2 : Int) ^ 63 ≤ x) (hi : x < (2 : Int) ^ 63) :
    (iw x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) (by simpa using lo) (by simpa using hi)

/-- Two in-range snapshot values collide only if they are equal. -/
theorem iw_inj {x y : Int} (lox : -(2 : Int) ^ 63 ≤ x) (hix : x < (2 : Int) ^ 63)
    (loy : -(2 : Int) ^ 63 ≤ y) (hiy : y < (2 : Int) ^ 63) : iw x = iw y ↔ x = y := by
  constructor
  · intro h
    rw [← toInt_iw lox hix, ← toInt_iw loy hiy, h]
  · intro h; rw [h]

/-- The machine's signed compare is `<` on in-range snapshot values. -/
theorem slt_iw {x y : Int} (lox : -(2 : Int) ^ 63 ≤ x) (hix : x < (2 : Int) ^ 63)
    (loy : -(2 : Int) ^ 63 ≤ y) (hiy : y < (2 : Int) ^ 63) :
    BitVec.slt (iw x) (iw y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, toInt_iw lox hix, toInt_iw loy hiy]

/-! ## The running machine -/

/-- `Running regions image start index steps cycles s f m`: the machine has gone
from `start` to `s`, is parked at code slot `index`, has retired `steps`
instructions for `cycles` modeled cycles, its register file is the 64-bit image
of the integer snapshot `f`, and its memory is exactly `m`. -/
structure Running (regions : MemoryRegions) (image : Image) (start : State)
    (index steps cycles : Nat) (s : State) (f : Reg → Int) (m : Word → Word) : Prop where
  reaches : Reaches regions image start index steps cycles s
  regs : ∀ r, s.getReg r = iw (f r)
  mems : ∀ a, s.getMem a = m a

variable {regions : MemoryRegions} {image : Image} {start : State}
  {index steps cycles : Nat} {s : State} {f : Reg → Int} {m : Word → Word}

/-- Enter the program at a known slot with a known register snapshot. -/
theorem Running.enter (hpc : s.pc = pcAt index) (hregs : ∀ r, s.getReg r = iw (f r)) :
    Running regions image s index 0 0 s f s.getMem :=
  ⟨Reaches.enter hpc, hregs, fun _ => rfl⟩

/-- The shared ALU advance: any instruction whose effect is "write `iw v` to
`rd`, then `pc += 4`" carries the snapshot forward with no side condition on `v`. -/
theorem Running.aluStep (h : Running regions image start index steps cycles s f m)
    {instr : Instr} {rd : Reg} {v : Int} {price : Nat}
    (hrd : rd ≠ .x0)
    (hsem : execInstrBr s instr = (s.setReg rd (iw v)).setPC (s.pc + 4))
    (hprice : instructionCycles (.base instr) = price)
    (hbound : index < 2 ^ 40)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base instr))
    (hallowed : instructionMemoryAllowed (some regions) image s (.base instr) = true)
    (hstep : ordinaryStep s (.base instr) = some (execInstrBr s instr)) :
    Running regions image start (index + 1) (steps + 1) (cycles + price)
      (execInstrBr s instr) (upd f rd v) m where
  reaches := by
    refine h.reaches.step ?_ hprice hbound hcode hallowed hstep
    rw [hsem]
    show s.pc + 4 = pcAt (index + 1)
    exact pc_step h.reaches.at_pc
  regs := by
    intro r
    rw [hsem, getReg_aluWrite hrd]
    by_cases hr : r = rd
    · subst hr; rw [if_pos rfl, upd_same]
    · rw [if_neg hr, upd_ne f v hr, h.regs r]
  mems := by
    intro a
    rw [hsem, Hoare.getMem_setPC, Hoare.getMem_setReg]
    exact h.mems a

/-! ### One combinator per opcode used by the dim-5 image

Each takes the two genuinely semantic facts (`rd ≠ .x0`, and for shifts/compares
the range bound) and leaves fetch, decode, price and memory-permission checks to
`autoParam`s that `decide`/`rfl` close at a concrete slot. -/

theorem Running.add (h : Running regions image start index steps cycles s f m) {rd rs1 rs2 : Reg}
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.ADD rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.ADD rd rs1 rs2)) (upd f rd (f rs1 + f rs2)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (s.getReg rs1 + s.getReg rs2)).setPC (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, iw_add]) rfl hbound hcode rfl rfl

theorem Running.sub (h : Running regions image start index steps cycles s f m) {rd rs1 rs2 : Reg}
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.SUB rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.SUB rd rs1 rs2)) (upd f rd (f rs1 - f rs2)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (s.getReg rs1 - s.getReg rs2)).setPC (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, iw_sub]) rfl hbound hcode rfl rfl

theorem Running.mul (h : Running regions image start index steps cycles s f m) {rd rs1 rs2 : Reg}
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.MUL rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 2)
      (execInstrBr s (.MUL rd rs1 rs2)) (upd f rd (f rs1 * f rs2)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (s.getReg rs1 * s.getReg rs2)).setPC (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, iw_mul]) rfl hbound hcode rfl rfl

theorem Running.addi (h : Running regions image start index steps cycles s f m)
    {rd rs1 : Reg} {imm : BitVec 12} {c : Int}
    (hc : signExtend12 imm = iw c := by decide)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.ADDI rd rs1 imm)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.ADDI rd rs1 imm)) (upd f rd (f rs1 + c)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4) = _
    rw [h.regs rs1, hc, iw_add]) rfl hbound hcode rfl rfl

theorem Running.slli (h : Running regions image start index steps cycles s f m)
    {rd rs1 : Reg} {sh : BitVec 6}
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.SLLI rd rs1 sh)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.SLLI rd rs1 sh)) (upd f rd (f rs1 * 2 ^ sh.toNat)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (s.pc + 4) = _
    rw [h.regs rs1, iw_shiftLeft]) rfl hbound hcode rfl rfl

theorem Running.lui (h : Running regions image start index steps cycles s f m)
    {rd : Reg} {imm : BitVec 20} {c : Int}
    (hc : ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) = iw c := by decide)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.LUI rd imm)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.LUI rd imm)) (upd f rd c) m :=
  h.aluStep hrd (by
    show (s.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).setPC (s.pc + 4) = _
    rw [hc]) rfl hbound hcode rfl rfl

/-! ### Memory -/

/-- An aligned doubleword load from a permitted address. The caller supplies the
address in `Nat` form plus the value the memory snapshot holds there. -/
theorem Running.ld (h : Running regions image start index steps cycles s f m)
    {rd rs1 : Reg} {off : BitVec 12} {addr : Nat} {v : Int}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hperm : regions.permits image addr 8 false = true)
    (hfit : addr + 8 ≤ MEMORY_BYTES)
    (halign : addr % 8 = 0)
    (hv : m (BitVec.ofNat 64 addr) = iw v)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.LD rd rs1 off)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.LD rd rs1 off)) (upd f rd v) m := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hfit; omega
  have hperm' : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true := by
    rw [haddr, toNat_word hlt]; exact hperm
  have halign' : accessValid (s.getReg rs1 + signExtend12 off) 8 = true := by
    rw [haddr]; exact accessValid_dword hfit halign
  refine ⟨h.reaches.load hperm' halign' hbound hcode, ?_, ?_⟩
  · intro r
    show ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4)).getReg r = _
    rw [getReg_aluWrite hrd]
    by_cases hr : r = rd
    · subst hr; rw [if_pos rfl, upd_same, haddr, h.mems, hv]
    · rw [if_neg hr, upd_ne f v hr, h.regs r]
  · intro a
    show ((s.setReg rd (s.getMem (s.getReg rs1 + signExtend12 off))).setPC (s.pc + 4)).getMem a = _
    rw [Hoare.getMem_setPC, Hoare.getMem_setReg]
    exact h.mems a

/-- An aligned doubleword store to a permitted address. -/
theorem Running.sd (h : Running regions image start index steps cycles s f m)
    {rs1 rs2 : Reg} {off : BitVec 12} {addr : Nat}
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 addr)
    (hperm : regions.permits image addr 8 true = true)
    (hfit : addr + 8 ≤ MEMORY_BYTES)
    (halign : addr % 8 = 0)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.SD rs1 rs2 off)) f
      (fun a => if a = BitVec.ofNat 64 addr then iw (f rs2) else m a) := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hfit; omega
  have hperm' : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true := by
    rw [haddr, toNat_word hlt]; exact hperm
  have halign' : accessValid (s.getReg rs1 + signExtend12 off) 8 = true := by
    rw [haddr]; exact accessValid_dword hfit halign
  refine ⟨h.reaches.store hperm' halign' hbound hcode, ?_, ?_⟩
  · intro r
    show ((s.setMem _ (s.getReg rs2)).setPC (s.pc + 4)).getReg r = _
    rw [Hoare.getReg_setPC, Hoare.getReg_setMem]
    exact h.regs r
  · intro a
    show ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4)).getMem a = _
    rw [Hoare.getMem_setPC, Hoare.getMem_setMem, haddr, h.regs rs2]
    by_cases ha : a = BitVec.ofNat 64 addr
    · rw [if_pos ha, if_pos ha]
    · rw [if_neg ha, if_neg ha]; exact h.mems a

/-! ### Branches -/

theorem Running.beqFall (h : Running regions image start index steps cycles s f m)
    {rs1 rs2 : Reg} {off : BitVec 13}
    (hne : iw (f rs1) ≠ iw (f rs2))
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.BEQ rs1 rs2 off)) f m := by
  have hsem : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (s.pc + 4) := by
    show (if s.getReg rs1 == s.getReg rs2 then _ else _) = _
    rw [h.regs rs1, h.regs rs2, beq_eq_false_iff_ne.mpr hne]; rfl
  refine ⟨h.reaches.branchFall (by rw [hsem]; rfl) hbound hcode rfl rfl ?_, ?_, ?_⟩
  · show (if memoryArgumentsValid s (.BEQ rs1 rs2 off) then _ else _) = _
    rfl
  · intro r; rw [hsem, Hoare.getReg_setPC]; exact h.regs r
  · intro a; rw [hsem, Hoare.getMem_setPC]; exact h.mems a

theorem Running.beqTake (h : Running regions image start index steps cycles s f m)
    {rs1 rs2 : Reg} {off : BitVec 13} {target : Nat}
    (heq : iw (f rs1) = iw (f rs2))
    (htarget : pcAt index + signExtend13 off = pcAt target := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 off)) := by rfl) :
    Running regions image start target (steps + 1) (cycles + 1)
      (execInstrBr s (.BEQ rs1 rs2 off)) f m := by
  have hsem : execInstrBr s (.BEQ rs1 rs2 off) = s.setPC (s.pc + signExtend13 off) := by
    show (if s.getReg rs1 == s.getReg rs2 then _ else _) = _
    rw [h.regs rs1, h.regs rs2, beq_iff_eq.mpr heq]; rfl
  refine ⟨h.reaches.branchTake (by rw [hsem]; show s.pc + _ = _; rw [h.reaches.at_pc]; exact htarget)
    hbound hcode rfl rfl ?_, ?_, ?_⟩
  · show (if memoryArgumentsValid s (.BEQ rs1 rs2 off) then _ else _) = _
    rfl
  · intro r; rw [hsem, Hoare.getReg_setPC]; exact h.regs r
  · intro a; rw [hsem, Hoare.getMem_setPC]; exact h.mems a

theorem Running.bltFall (h : Running regions image start index steps cycles s f m)
    {rs1 rs2 : Reg} {off : BitVec 13}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (lo2 : -(2 : Int) ^ 63 ≤ f rs2) (hi2 : f rs2 < (2 : Int) ^ 63)
    (hge : f rs2 ≤ f rs1)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.BLT rs1 rs2 off)) f m := by
  have hsem : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (s.pc + 4) := by
    show (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then _ else _) = _
    rw [h.regs rs1, h.regs rs2, slt_iw lo1 hi1 lo2 hi2, decide_eq_false (by omega)]
    rfl
  refine ⟨h.reaches.branchFall (by rw [hsem]; rfl) hbound hcode rfl rfl ?_, ?_, ?_⟩
  · show (if memoryArgumentsValid s (.BLT rs1 rs2 off) then _ else _) = _
    rfl
  · intro r; rw [hsem, Hoare.getReg_setPC]; exact h.regs r
  · intro a; rw [hsem, Hoare.getMem_setPC]; exact h.mems a

theorem Running.bltTake (h : Running regions image start index steps cycles s f m)
    {rs1 rs2 : Reg} {off : BitVec 13} {target : Nat}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (lo2 : -(2 : Int) ^ 63 ≤ f rs2) (hi2 : f rs2 < (2 : Int) ^ 63)
    (hlt : f rs1 < f rs2)
    (htarget : pcAt index + signExtend13 off = pcAt target := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.BLT rs1 rs2 off)) := by rfl) :
    Running regions image start target (steps + 1) (cycles + 1)
      (execInstrBr s (.BLT rs1 rs2 off)) f m := by
  have hsem : execInstrBr s (.BLT rs1 rs2 off) = s.setPC (s.pc + signExtend13 off) := by
    show (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then _ else _) = _
    rw [h.regs rs1, h.regs rs2, slt_iw lo1 hi1 lo2 hi2, decide_eq_true hlt]
    rfl
  refine ⟨h.reaches.branchTake (by rw [hsem]; show s.pc + _ = _; rw [h.reaches.at_pc]; exact htarget)
    hbound hcode rfl rfl ?_, ?_, ?_⟩
  · show (if memoryArgumentsValid s (.BLT rs1 rs2 off) then _ else _) = _
    rfl
  · intro r; rw [hsem, Hoare.getReg_setPC]; exact h.regs r
  · intro a; rw [hsem, Hoare.getMem_setPC]; exact h.mems a

/-! ## Finishing -/

/-- A `Running` chain that is parked on the halt sequence's `ECALL`, with the
contract's selector and status already in `x5` and `x10`, yields exactly the
triple `riscvDimensionSolvesWithin_of_deterministic` consumes. -/
theorem Running.finish (h : Running regions image start index steps cycles s f m) {W : Nat}
    (selector : f (.x5) = 1) (status : f (.x10) = 0)
    (fetched : fetch image s = some (.base .ECALL))
    (fuel : cycles + 1 ≤ W) :
    let result := execute image W start (some regions)
    result.exit = .success ∧ result.state = s ∧ result.cycles ≤ cycles + 1 :=
  h.reaches.toRunsWithin.halt fetched (by rw [h.regs, selector]; rfl)
    (by rw [h.regs, status]; rfl) fuel


/-! ## Unsigned division

`DIVU` is the one arithmetic instruction whose `Int` transport needs both operands
to be *nonnegative* representatives: the machine divides the raw bit patterns. -/

/-- A nonnegative in-range snapshot value reads back as a `Nat` exactly. -/
theorem toNat_iw {x : Int} (lo : 0 ≤ x) (hi : x < 2 ^ 64) : (iw x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]
  congr 1
  exact Int.emod_eq_of_lt lo (by exact_mod_cast hi)

theorem iw_ne_zero {y : Int} (lo : 0 < y) (hi : y < 2 ^ 64) : (iw y == 0#64) = false := by
  have h : (iw y).toNat = y.toNat := toNat_iw lo.le hi
  have hpos : 0 < y.toNat := by omega
  refine beq_eq_false_iff_ne.mpr fun hzero => ?_
  rw [hzero] at h
  simp at h
  omega

theorem iw_divu {x y : Int} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) (hy0 : 0 < y) (hy1 : y < 2 ^ 64) :
    rv64_divu (iw x) (iw y) = iw (x / y) := by
  have hq0 : 0 ≤ x / y := Int.ediv_nonneg hx0 hy0.le
  have hq1 : x / y < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self _ hx0) hx1
  have hcast : ((x.toNat / y.toNat : Nat) : Int) = x / y := by
    push_cast [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0.le]
    omega
  rw [rv64_divu, if_neg (by rw [iw_ne_zero hy0 hy1]; exact Bool.false_ne_true)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, toNat_iw hx0 hx1, toNat_iw hy0.le hy1, toNat_iw hq0 hq1]
  omega

/-- Unsigned division of two nonnegative in-range snapshot values. -/
theorem Running.divu (h : Running regions image start index steps cycles s f m)
    {rd rs1 rs2 : Reg}
    (hx0 : 0 ≤ f rs1) (hx1 : f rs1 < 2 ^ 64)
    (hy0 : 0 < f rs2) (hy1 : f rs2 < 2 ^ 64)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.DIVU rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 4)
      (execInstrBr s (.DIVU rd rs1 rs2)) (upd f rd (f rs1 / f rs2)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (rv64_divu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, iw_divu hx0 hx1 hy0 hy1]) rfl hbound hcode rfl rfl

/-! ## Reshaping -/

/-- Replace the register snapshot by a pointwise-equal one. -/
theorem Running.congrRegs (h : Running regions image start index steps cycles s f m)
    {g : Reg → Int} (hfg : ∀ r, f r = g r) :
    Running regions image start index steps cycles s g m :=
  ⟨h.reaches, fun r => (h.regs r).trans (by rw [hfg r]), h.mems⟩

/-- Replace the memory snapshot by a pointwise-equal one. -/
theorem Running.congrMem (h : Running regions image start index steps cycles s f m)
    {m' : Word → Word} (hmm : ∀ a, m a = m' a) :
    Running regions image start index steps cycles s f m' :=
  ⟨h.reaches, h.regs, fun a => (h.mems a).trans (hmm a)⟩

/-- Weaken the retired-instruction and cycle counts to a bounded run. Useful when a
loop body must expose a uniform per-iteration price. -/
theorem Running.bounded (h : Running regions image start index steps cycles s f m)
    {budget : Nat} (hle : cycles ≤ budget) : RunsWithin regions image start s budget :=
  h.reaches.toRunsWithin.mono hle

/-- Any state can be entered with the canonical snapshot read off its own registers. -/
theorem Running.enterSelf (s : State) (regions : MemoryRegions) (image : Image) {index : Nat}
    (hpc : s.pc = pcAt index) :
    Running regions image s index 0 0 s (fun r => (s.getReg r).toInt) s.getMem :=
  Running.enter hpc (fun r => BitVec.ofInt_toInt.symm)

end HermiteSVP.StepLib
