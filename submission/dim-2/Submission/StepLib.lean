import Submission.RiscvHoare

/-!
# `StepLib` — integer-transport step combinators for straight-line RV64IM

`Hoare.Reaches` tracks *control*: which code slot the machine is parked at, how
many instructions it retired and what they cost. It says nothing about the
*values* in the register file, so a payload proof still has to unfold
`execInstrBr` by hand — and an `n`-instruction image nests `execInstrBr` `n`
deep, which is the `whnf` blow-up that makes naive unrolling impossible.

`Running` closes that gap. It bundles `Reaches` with

* `regs`, an **abstract integer snapshot** `f : Reg → Int` of the register file, and
* `mems`, the exact memory contents `m : Word → Word`,

so one emitted line advances control *and* values together, and the emitted
proof never asks for `getReg` of a deeply nested state. Every side condition
(fetch, decode, price, memory permission) is discharged inside the combinator
with the state kept abstract, so applying it to a 40-deep state term costs
nothing.

## Why the transport is almost free

`BitVec.ofInt 64` is a ring homomorphism onto `ZMod (2^64)`: `ofInt_add`,
`ofInt_mul` and `ofInt_neg` hold **unconditionally**. So `ADD`, `SUB`, `MUL`,
`ADDI` and `LUI` carry exact `Int` values with *no* overflow side condition —
the machine's wraparound is already the arithmetic of the snapshot.

Bounds are needed only where a *comparison* or a *round trip* happens: `SLT`,
`SLTIU`, `REM`, and the final store, whose `BitVec.toInt` must round-trip.
-/

namespace HermiteSVP.StepLib

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare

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
  rw [MachineState.getReg_setPC]
  by_cases h : r = rd
  · subst h; rw [if_pos rfl, MachineState.getReg_setReg_eq hrd]
  · rw [if_neg h, MachineState.getReg_setReg_ne s rd r v (Ne.symm h)]

/-! ## `BitVec.ofInt` is a ring hom — the unconditional rewrites -/

theorem iw_add (x y : Int) : iw x + iw y = iw (x + y) := (BitVec.ofInt_add x y).symm

theorem iw_mul (x y : Int) : iw x * iw y = iw (x * y) := (BitVec.ofInt_mul x y).symm

theorem iw_sub (x y : Int) : iw x - iw y = iw (x - y) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, iw_add, Int.sub_eq_add_neg]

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

/-- The machine's 0/1 selector word is the image of the 0/1 integer selector. -/
theorem ofInt_flag (c : Prop) [Decidable c] :
    (if c then (1 : Word) else 0) = iw (if c then 1 else 0) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; decide
  · rw [if_neg h, if_neg h]; decide

/-- `SLT` on in-range snapshot values. -/
theorem slt_flag {x y : Int} (lox : -(2 : Int) ^ 63 ≤ x) (hix : x < (2 : Int) ^ 63)
    (loy : -(2 : Int) ^ 63 ≤ y) (hiy : y < (2 : Int) ^ 63) :
    (if BitVec.slt (iw x) (iw y) then (1 : Word) else 0) = iw (if x < y then 1 else 0) := by
  rw [slt_iw lox hix loy hiy]
  by_cases hc : x < y
  · rw [decide_eq_true hc, if_pos hc]; decide
  · rw [decide_eq_false hc, if_neg hc]; decide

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

/-- The canonical snapshot of a state: every register read back as a signed integer. -/
def snapOf (s : State) : Reg → Int := fun r => (s.getReg r).toInt

/-- Enter the program at a known slot. The snapshot is the state's own
round-tripped register file, so no side condition is needed. -/
theorem Running.enter {index : Nat} (hpc : s.pc = pcAt index) :
    Running regions image s index 0 0 s (snapOf s) s.getMem :=
  ⟨Reaches.enter hpc, fun _ => BitVec.ofInt_toInt.symm, fun _ => rfl⟩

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

/-! ### One combinator per opcode -/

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

theorem Running.lui (h : Running regions image start index steps cycles s f m)
    {rd : Reg} {imm : BitVec 20} {c : Int}
    (hc : ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64) = iw c := by decide)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.LUI rd imm)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.LUI rd imm)) (upd f rd c) m :=
  h.aluStep hrd (by
    show (s.setReg rd ((imm.zeroExtend 32 <<< 12 : BitVec 32).signExtend 64)).setPC
      (s.pc + 4) = _
    rw [hc]) rfl hbound hcode rfl rfl

theorem Running.slt (h : Running regions image start index steps cycles s f m) {rd rs1 rs2 : Reg}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (lo2 : -(2 : Int) ^ 63 ≤ f rs2) (hi2 : f rs2 < (2 : Int) ^ 63)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.SLT rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.SLT rd rs1 rs2)) (upd f rd (if f rs1 < f rs2 then 1 else 0)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (if BitVec.slt (s.getReg rs1) (s.getReg rs2) then 1 else 0)).setPC
      (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, slt_flag lo1 hi1 lo2 hi2]) rfl hbound hcode rfl rfl

/-! ### Memory -/

/-- An aligned doubleword load from a permitted address. -/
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
    show ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4)).getReg r = _
    rw [Hoare.getReg_setPC, Hoare.getReg_setMem]
    exact h.regs r
  · intro a
    show ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4)).getMem a = _
    rw [Hoare.getMem_setPC, Hoare.getMem_setMem, haddr, h.regs rs2]
    by_cases ha : a = BitVec.ofNat 64 addr
    · rw [if_pos ha, if_pos ha]
    · rw [if_neg ha, if_neg ha]; exact h.mems a

/-! ## Finishing -/

/-- The `ECALL` at the parked slot is fetched from the submitted image. -/
theorem Running.fetchEcall (h : Running regions image start index steps cycles s f m)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base .ECALL) := by rfl) :
    fetch image s = some (.base .ECALL) :=
  fetch_of_code image s index (.base .ECALL) hbound (h.reaches.at_pc.trans rfl) hcode

/-- A `Running` chain parked on the halt sequence's `ECALL`, with the contract's
selector and status already in `x5` and `x10`, yields exactly the triple
`riscvDimensionSolvesWithin_of_deterministic` consumes. -/
theorem Running.finish (h : Running regions image start index steps cycles s f m) {W : Nat}
    (selector : f (.x5) = 1) (status : f (.x10) = 0)
    (fetched : fetch image s = some (.base .ECALL))
    (fuel : cycles + 1 ≤ W) :
    let result := execute image W start (some regions)
    result.exit = .success ∧ result.state = s ∧ result.cycles ≤ cycles + 1 :=
  h.reaches.toRunsWithin.halt fetched (by rw [h.regs, selector]; decide)
    (by rw [h.regs, status]; decide) fuel

/-! ## Magnitude bookkeeping -/

theorem bnd_mul {a b A B : Int} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

theorem bnd_add {a b A B : Int} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem bnd_sub {a b A B : Int} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem bnd_mono {a A B : Int} (ha : |a| ≤ A) (hAB : A ≤ B) : |a| ≤ B := ha.trans hAB

/-- Turn a magnitude bound below `2^63` into the two-sided range the bounded
rewrites want. -/
theorem range_of_bnd {a A : Int} (ha : |a| ≤ A) (hA : A < (2 : Int) ^ 63) :
    -(2 : Int) ^ 63 ≤ a ∧ a < (2 : Int) ^ 63 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ha
  exact ⟨by linarith, by linarith⟩

end HermiteSVP.StepLib
