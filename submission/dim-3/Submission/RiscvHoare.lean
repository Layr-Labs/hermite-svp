import Submission.Input

/-!
# `RiscvHoare` — a structured Hoare/step combinator library for RV64IM proofs

`Submission/Copy.lean` in the checked-in starter spends 274 lines on ten
instructions because every instruction repeats, by hand:

* a `fetch_of_code` application with its literal code index,
* a `GuardedRuns.ordinary` application with two `rfl`s,
* a `change s.pc + 4 = _; rw [pc]; rfl` program-counter bookkeeping step,
* and, for loads and stores, a bespoke region-permission argument.

That does not scale to the 80–200 instruction programs needed for LLL or
Minkowski enumeration. This file packages all four obligations into
*combinators* whose side conditions are discharged by `autoParam`s, so one
instruction costs one line.

## Layers

1. `pcAt` — code-slot addressing, with the successor/offset lemmas that make
   program-counter bookkeeping automatic.
2. `Reaches` — a Hoare-style assertion "`start` reaches `s`, parked at code
   slot `index`, having retired `steps` instructions for `cycles` modeled
   cycles". `Reaches.alu`, `.load`, `.store`, `.branchFall`, `.branchTake`
   advance it one instruction at a time.
3. `RunsWithin` — the *bounded* relation used for worst-case accounting, where
   cycles are an upper bound rather than an exact count. Closed under `trans`
   and `mono`, and `RunsWithin.halt` converts it directly into the
   `execute … = success ∧ cycles ≤ W` shape that
   `riscvDimensionSolvesWithin_of_deterministic` consumes.
4. `RunsWithin.iterate` / `RunsWithin.whileLoop` — generic counted and
   measure-decreasing loop induction that accumulate worst-case cycles for you.
5. Memory frame and region lemmas for `k × k` basis matrices and scratch
   arrays.

Everything here is `sorry`-free and axiom-clean: only `propext`,
`Classical.choice` and `Quot.sound` are reachable, as the comparator requires.
-/

namespace HermiteSVP.Hoare

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Layer 0: cycle prices are positive -/

/-- Every modeled instruction costs at least one cycle. This is what lets a
`steps ≤ cycles` invariant ride along for free, so fuel never has to be tracked
separately from the scored cycle count. -/
theorem one_le_instructionCycles (i : Instruction) : 1 ≤ instructionCycles i := by
  -- `decide` is unavailable here: after `cases` the goal still mentions the
  -- instruction's register/immediate fields as free variables, even though
  -- `instructionCycles` has already reduced to a numeral. Closed proof terms,
  -- accepted up to definitional unfolding of that numeral, do the job.
  have h1 : (1 : Nat) ≤ 1 := by omega
  have h2 : (1 : Nat) ≤ 2 := by omega
  have h4 : (1 : Nat) ≤ 4 := by omega
  cases i with
  | base b => cases b <;> first | exact h1 | exact h2 | exact h4
  | word op _ _ _ => cases op <;> first | exact h1 | exact h2 | exact h4
  | sraiw _ _ _ => exact h1

/-! ## Layer 1: code-slot addressing -/

/-- Byte address of code slot `index`. The submitted image begins at `0x1000`. -/
def pcAt (index : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * index)

@[simp] theorem pcAt_zero : pcAt 0 = 0x1000 := by decide

/-- Falling through one instruction moves to the next code slot. -/
theorem pcAt_succ (index : Nat) : pcAt index + 4 = pcAt (index + 1) := by
  show BitVec.ofNat 64 (4096 + 4 * index) + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

/-- A straight-line instruction leaves the program counter one slot further on,
given only that it reports `s.pc + 4`. -/
theorem pc_step {s : State} {index : Nat} (hpc : s.pc = pcAt index) :
    s.pc + 4 = pcAt (index + 1) := by rw [hpc, pcAt_succ]

/-! ## Layer 2: the straight-line Hoare assertion -/

variable {regions : MemoryRegions} {image : Image} {start : State}

/-- `Reaches regions image start index steps cycles s` says the machine goes
from `start` to `s` in exactly `steps` retired instructions costing exactly
`cycles` modeled cycles, and that `s` is parked at code slot `index`.

The `fuel_le` field records `steps ≤ cycles`, which every instruction preserves
because no modeled instruction is free. It is what `RunsWithin.halt` uses to
turn a cycle budget into a fuel budget without a second induction. -/
structure Reaches (regions : MemoryRegions) (image : Image) (start : State)
    (index steps cycles : Nat) (s : State) : Prop where
  runs : GuardedRuns regions image start s steps cycles
  at_pc : s.pc = pcAt index
  fuel_le : steps ≤ cycles

/-- Enter a block at a known code slot. -/
theorem Reaches.enter {s : State} {index : Nat} (hpc : s.pc = pcAt index) :
    Reaches regions image s index 0 0 s :=
  ⟨GuardedRuns.zero _ _ _, hpc, Nat.le_refl 0⟩

/-- The general one-instruction advance. Every specialised stepper below is a
thin wrapper that pins down `next` and discharges the side conditions. -/
theorem Reaches.step {s next : State} {index steps cycles price : Nat}
    {instr : Instruction} (h : Reaches regions image start index steps cycles s)
    (hpcNext : next.pc = pcAt (index + 1))
    (hprice : instructionCycles instr = price)
    (hbound : index < 2 ^ 40)
    (hcode : (image.code[index]?).bind decodeInstruction = some instr)
    (hallowed : instructionMemoryAllowed (some regions) image s instr = true)
    (hstep : ordinaryStep s instr = some next) :
    Reaches regions image start (index + 1) (steps + 1) (cycles + price) next := by
  have hfetch : fetch image s = some instr :=
    fetch_of_code image s index instr hbound (h.at_pc.trans rfl) hcode
  have hrun : GuardedRuns regions image s next 1 price := by
    rw [← hprice]; exact GuardedRuns.ordinary hfetch hallowed hstep
  refine ⟨h.runs.thenDo hrun, hpcNext, ?_⟩
  have hcarry := h.fuel_le
  have hpos := hprice ▸ one_le_instructionCycles instr
  omega

/-- One straight-line ALU instruction. All four side conditions are `rfl` or
`decide` for a concrete instruction at a concrete code slot, so a basic block
is one `.alu` call per instruction.

`price` defaults to `1`; pass `2` for `MUL`/`MULH` and `4` for `DIV`/`REM`.
The `hprice` check makes a wrong price a compile error, never a silent
under-count of `W`. -/
theorem Reaches.alu {s : State} {index steps cycles : Nat}
    (h : Reaches regions image start index steps cycles s) (instr : Instr)
    (price : Nat := 1)
    (hprice : instructionCycles (.base instr) = price := by rfl)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base instr) := by rfl)
    (hallowed : instructionMemoryAllowed (some regions) image s (.base instr) = true := by rfl)
    (hstep : ordinaryStep s (.base instr) = some (execInstrBr s instr) := by rfl)
    (hadvance : (execInstrBr s instr).pc = s.pc + 4 := by rfl) :
    Reaches regions image start (index + 1) (steps + 1) (cycles + price)
      (execInstrBr s instr) :=
  h.step (by rw [hadvance, pc_step h.at_pc]) hprice hbound hcode hallowed hstep

/-- An aligned doubleword load. The caller supplies only the two genuinely
semantic facts: the address is inside a readable region, and it is aligned. -/
theorem Reaches.load {s : State} {index steps cycles : Nat} {rd rs1 : Reg} {off : BitVec 12}
    (h : Reaches regions image start index steps cycles s)
    (hperm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true)
    (halign : accessValid (s.getReg rs1 + signExtend12 off) 8 = true)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.LD rd rs1 off)) := by rfl) :
    Reaches regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.LD rd rs1 off)) := by
  refine h.step (by rw [show (execInstrBr s (.LD rd rs1 off)).pc = s.pc + 4 from rfl,
    pc_step h.at_pc]) rfl hbound hcode hperm ?_
  show (if accessValid (s.getReg rs1 + signExtend12 off) 8 then _ else _) = _
  rw [halign]; rfl

/-- An aligned doubleword store. -/
theorem Reaches.store {s : State} {index steps cycles : Nat} {rs1 rs2 : Reg} {off : BitVec 12}
    (h : Reaches regions image start index steps cycles s)
    (hperm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true)
    (halign : accessValid (s.getReg rs1 + signExtend12 off) 8 = true)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)) := by rfl) :
    Reaches regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.SD rs1 rs2 off)) := by
  refine h.step (by rw [show (execInstrBr s (.SD rs1 rs2 off)).pc = s.pc + 4 from rfl,
    pc_step h.at_pc]) rfl hbound hcode hperm ?_
  show (if accessValid (s.getReg rs1 + signExtend12 off) 8 then _ else _) = _
  rw [halign]; rfl

/-- A conditional branch that is **not** taken: control falls through to the
next slot. `hfall` is the caller's proof that `execInstrBr` chose `s.pc + 4`,
which for a concrete branch reduces to the negation of its guard. -/
theorem Reaches.branchFall {s : State} {index steps cycles : Nat} {instr : Instr}
    (h : Reaches regions image start index steps cycles s)
    (hfall : (execInstrBr s instr).pc = s.pc + 4)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base instr) := by rfl)
    (hprice : instructionCycles (.base instr) = 1 := by rfl)
    (hallowed : instructionMemoryAllowed (some regions) image s (.base instr) = true := by rfl)
    (hstep : ordinaryStep s (.base instr) = some (execInstrBr s instr) := by rfl) :
    Reaches regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s instr) :=
  h.step (by rw [hfall, pc_step h.at_pc]) hprice hbound hcode hallowed hstep

/-- A conditional branch that **is** taken, landing at code slot `target`.
`htake` supplies the taken program counter and `htarget` resolves the signed
offset; both are `decide`-able once the branch guard is known. -/
theorem Reaches.branchTake {s : State} {index steps cycles target : Nat} {instr : Instr}
    (h : Reaches regions image start index steps cycles s)
    (htake : (execInstrBr s instr).pc = pcAt target)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base instr) := by rfl)
    (hprice : instructionCycles (.base instr) = 1 := by rfl)
    (hallowed : instructionMemoryAllowed (some regions) image s (.base instr) = true := by rfl)
    (hstep : ordinaryStep s (.base instr) = some (execInstrBr s instr) := by rfl) :
    Reaches regions image start target (steps + 1) (cycles + 1) (execInstrBr s instr) := by
  have hfetch : fetch image s = some (.base instr) :=
    fetch_of_code image s index (.base instr) hbound (h.at_pc.trans rfl) hcode
  have hrun : GuardedRuns regions image s (execInstrBr s instr) 1 1 := by
    -- `rw [← hprice]` would rewrite both literal `1`s; rewrite forwards instead.
    have base := GuardedRuns.ordinary hfetch hallowed hstep
    rwa [hprice] at base
  refine ⟨h.runs.thenDo hrun, htake, ?_⟩
  have := h.fuel_le; omega

/-- Retarget the recorded code slot through a proved program-counter equality.
Useful when a loop body ends at a slot named differently by the invariant. -/
theorem Reaches.retarget {s : State} {index steps cycles target : Nat}
    (h : Reaches regions image start index steps cycles s) (hpc : s.pc = pcAt target) :
    Reaches regions image start target steps cycles s :=
  ⟨h.runs, hpc, h.fuel_le⟩

/-! ## Layer 3: bounded runs and worst-case accounting -/

/-- `RunsWithin regions image start finish budget`: the machine reaches
`finish` from `start` spending **at most** `budget` modeled cycles, and needing
at most that much instruction fuel.

This is the relation to carry through data-dependent control flow, where
`GuardedRuns`' exact cycle count is unavailable. It is a monoid under `trans`
and monotone in the budget, which is all the loop lemmas need. -/
def RunsWithin (regions : MemoryRegions) (image : Image) (start finish : State)
    (budget : Nat) : Prop :=
  ∃ steps cycles : Nat, steps ≤ cycles ∧ cycles ≤ budget ∧
    GuardedRuns regions image start finish steps cycles

theorem RunsWithin.refl (regions : MemoryRegions) (image : Image) (s : State) :
    RunsWithin regions image s s 0 :=
  ⟨0, 0, Nat.le_refl 0, Nat.le_refl 0, GuardedRuns.zero _ _ _⟩

theorem RunsWithin.mono {finish : State} {budget budget' : Nat}
    (h : RunsWithin regions image start finish budget) (hle : budget ≤ budget') :
    RunsWithin regions image start finish budget' := by
  obtain ⟨steps, cycles, hsc, hcb, hrun⟩ := h
  exact ⟨steps, cycles, hsc, hcb.trans hle, hrun⟩

theorem RunsWithin.trans {middle finish : State} {b₁ b₂ : Nat}
    (first : RunsWithin regions image start middle b₁)
    (second : RunsWithin regions image middle finish b₂) :
    RunsWithin regions image start finish (b₁ + b₂) := by
  obtain ⟨s₁, c₁, h₁, g₁, r₁⟩ := first
  obtain ⟨s₂, c₂, h₂, g₂, r₂⟩ := second
  exact ⟨s₁ + s₂, c₁ + c₂, by omega, by omega, r₁.thenDo r₂⟩

/-- An exactly-costed block is a bounded block at its own price. -/
theorem RunsWithin.ofGuarded {finish : State} {steps cycles : Nat}
    (hrun : GuardedRuns regions image start finish steps cycles) (hsc : steps ≤ cycles) :
    RunsWithin regions image start finish cycles :=
  ⟨steps, cycles, hsc, Nat.le_refl _, hrun⟩

/-- A `Reaches` chain forgets its exact count and becomes a bounded run. -/
theorem Reaches.toRunsWithin {s : State} {index steps cycles : Nat}
    (h : Reaches regions image start index steps cycles s) :
    RunsWithin regions image start s cycles :=
  RunsWithin.ofGuarded h.runs h.fuel_le

/-- **The top-level combinator.** A bounded run that ends on a successful HALT
gives exactly the three facts
`riscvDimensionSolvesWithin_of_deterministic` asks for: a successful exit, the
final state, and a cycle count inside the claimed budget.

Note the budget accounting: `budget` covers everything before the `ECALL`, and
the HALT itself costs one more cycle, so a claim of `W` needs
`budget + 1 ≤ W`. -/
theorem RunsWithin.halt {finish : State} {budget W : Nat}
    (run : RunsWithin regions image start finish budget)
    (fetched : fetch image finish = some (.base .ECALL))
    (selector : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (fuel : budget + 1 ≤ W) :
    let result := execute image W start (some regions)
    result.exit = .success ∧ result.state = finish ∧ result.cycles ≤ budget + 1 := by
  obtain ⟨steps, cycles, hsc, hcb, hrun⟩ := run
  have hsplit : W = steps + ((W - steps - 1) + 1) := by omega
  dsimp only
  rw [hsplit, hrun.halt_success fetched selector status (W - steps - 1)]
  refine ⟨rfl, rfl, ?_⟩
  show cycles + 1 ≤ budget + 1
  omega

/-! ## Layer 4: loop induction with automatic cycle accumulation -/

/-- **Counted loop.** If each of `N` iterations carries the invariant `I` one
step forward for at most `perIteration` cycles, the whole loop costs at most
`N * perIteration`. The iteration index is available to the body, so `I` may
mention it — this is the shape a `for i in [0, k)` basis sweep needs. -/
theorem RunsWithin.iterate {I : Nat → State → Prop} {perIteration N : Nat} {s₀ : State}
    (body : ∀ i s, i < N → I i s →
      ∃ t, RunsWithin regions image s t perIteration ∧ I (i + 1) t)
    (init : I 0 s₀) :
    ∃ t, RunsWithin regions image s₀ t (N * perIteration) ∧ I N t := by
  suffices h : ∀ m, m ≤ N → ∃ t, RunsWithin regions image s₀ t (m * perIteration) ∧ I m t by
    exact h N (Nat.le_refl N)
  intro m
  induction m with
  | zero => exact fun _ => ⟨s₀, by simpa using RunsWithin.refl regions image s₀, init⟩
  | succ m ih =>
    intro hm
    obtain ⟨u, runPrefix, hu⟩ := ih (by omega)
    obtain ⟨t, runBody, ht⟩ := body m u (by omega) hu
    refine ⟨t, ?_, ht⟩
    have := runPrefix.trans runBody
    rwa [show m * perIteration + perIteration = (m + 1) * perIteration from
      (Nat.succ_mul m perIteration).symm] at this

/-- **While loop with a decreasing measure.** The body may run whenever the
`Nat` measure is positive and must strictly decrease it; the loop then costs at
most `measure s₀ * perIteration` cycles and exits with the measure at zero.

This is the general termination argument for data-dependent RV64IM loops —
size reduction sweeps, swap loops in LLL, enumeration backtracking — where the
trip count is not a syntactic constant but the worst case still is. -/
theorem RunsWithin.whileLoop {I : State → Prop} {measure : State → Nat} {perIteration : Nat}
    (body : ∀ s, I s → 0 < measure s →
      ∃ t, RunsWithin regions image s t perIteration ∧ I t ∧ measure t < measure s)
    (s₀ : State) (init : I s₀) :
    ∃ t, RunsWithin regions image s₀ t (measure s₀ * perIteration) ∧ I t ∧ measure t = 0 := by
  suffices h : ∀ n s, I s → measure s ≤ n →
      ∃ t, RunsWithin regions image s t (measure s * perIteration) ∧ I t ∧ measure t = 0 by
    exact h (measure s₀) s₀ init (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro s hI hle
    have hzero : measure s = 0 := Nat.le_zero.mp hle
    exact ⟨s, by rw [hzero]; simpa using RunsWithin.refl regions image s, hI, hzero⟩
  | succ n ih =>
    intro s hI hle
    rcases Nat.eq_zero_or_pos (measure s) with hzero | hpos
    · exact ⟨s, by rw [hzero]; simpa using RunsWithin.refl regions image s, hI, hzero⟩
    · obtain ⟨u, runBody, hIu, hlt⟩ := body s hI hpos
      obtain ⟨t, runRest, hIt, hdone⟩ := ih u hIu (by omega)
      refine ⟨t, (runBody.trans runRest).mono ?_, hIt, hdone⟩
      have hstep : (measure u + 1) * perIteration ≤ measure s * perIteration :=
        Nat.mul_le_mul_right perIteration (by omega)
      rw [Nat.succ_mul] at hstep
      omega

/-! ## Layer 5: memory frame lemmas -/

/-- Reading back a stored word, or an untouched one. -/
@[simp] theorem getMem_setMem (s : State) (addr target value : Word) :
    (s.setMem addr value).getMem target = if target = addr then value else s.getMem target := by
  simp [MachineState.getMem, MachineState.setMem]

/-- Register writes never disturb data memory. -/
@[simp] theorem getMem_setReg (s : State) (r : Reg) (value target : Word) :
    (s.setReg r value).getMem target = s.getMem target := by
  cases r <;> simp [MachineState.getMem, MachineState.setReg]

/-- Program-counter writes never disturb data memory. -/
@[simp] theorem getMem_setPC (s : State) (value target : Word) :
    (s.setPC value).getMem target = s.getMem target := rfl

@[simp] theorem getReg_setPC (s : State) (value : Word) (r : Reg) :
    (s.setPC value).getReg r = s.getReg r := by
  cases r <;> rfl

@[simp] theorem getReg_setMem (s : State) (addr value : Word) (r : Reg) :
    (s.setMem addr value).getReg r = s.getReg r := by
  cases r <;> rfl

/-! ### Address arithmetic

The scored memory model indexes data memory by 64-bit words, so every frame
argument reduces to "two byte addresses below `2^64` are distinct". These two
lemmas carry that back and forth across `BitVec.ofNat`. -/

theorem toNat_word {addr : Nat} (h : addr < 2 ^ 64) : (BitVec.ofNat 64 addr).toNat = addr :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)

theorem word_ne {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hne : x ≠ y) :
    (BitVec.ofNat 64 x : Word) ≠ BitVec.ofNat 64 y := by
  intro heq
  exact hne (((toNat_word hx).symm.trans (congrArg BitVec.toNat heq)).trans (toNat_word hy))

theorem word_add {x y : Nat} :
    (BitVec.ofNat 64 x : Word) + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) :=
  (BitVec.ofNat_add ..).symm

/-- An eight-byte aligned access inside addressable memory passes the model's
range and alignment checks. -/
theorem accessValid_dword {addr : Nat} (hfit : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  have hlt : addr < 2 ^ 64 := by unfold MEMORY_BYTES at hfit; omega
  simp [accessValid, rangeValid, toNat_word hlt, halign, hfit]

/-! ### Region permissions

`Copy.lean` proves region membership from scratch for each access. These three
lemmas reduce every such obligation to plain `Nat` arithmetic that `omega`
closes, for the exact region layout the challenge fixes. -/

section Regions

variable {p k : Nat} {S a b : Nat}

/-- Any aligned slot inside the basis buffer is readable and writable. -/
theorem permits_input (image : Image) {addr width : Nat}
    (lo : DIMENSION_INPUT_BASE ≤ addr)
    (hi : addr + width ≤ DIMENSION_INPUT_BASE + inputBytes p k) (store : Bool) :
    (dimensionRegions p k image S a b).permits image addr width store = true := by
  have h : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) addr width = true := by
    simp only [regionContains, decide_eq_true_eq]; exact ⟨lo, hi⟩
  simp [MemoryRegions.permits, dimensionRegions, h]

/-- Any slot inside the output buffer is readable and writable. -/
theorem permits_output (image : Image) {addr width : Nat}
    (lo : riscvDimensionOutputBase p k ≤ addr)
    (hi : addr + width ≤ riscvDimensionOutputBase p k + outputBytes p k a b) (store : Bool) :
    (dimensionRegions p k image S a b).permits image addr width store = true := by
  have h : regionContains (riscvDimensionOutputBase p k, outputBytes p k a b) addr width = true := by
    simp only [regionContains, decide_eq_true_eq]; exact ⟨lo, hi⟩
  simp [MemoryRegions.permits, dimensionRegions, h]

/-- Any slot inside reserved scratch is readable and writable. The scratch byte
count is `(S - fixedSpaceBits p k image a b) / 8`, which `DimensionLayoutValid`
guarantees sits below the read-only embedded data. -/
theorem permits_scratch (image : Image) {addr width : Nat}
    (lo : riscvDimensionOutputBase p k + outputBytes p k a b ≤ addr)
    (hi : addr + width ≤ riscvDimensionOutputBase p k + outputBytes p k a b
      + (S - fixedSpaceBits p k image a b) / 8) (store : Bool) :
    (dimensionRegions p k image S a b).permits image addr width store = true := by
  have h : regionContains (riscvDimensionOutputBase p k + outputBytes p k a b,
      (S - fixedSpaceBits p k image a b) / 8) addr width = true := by
    simp only [regionContains, decide_eq_true_eq]; exact ⟨lo, hi⟩
  simp [MemoryRegions.permits, dimensionRegions, h]

/-! ### `k × k` basis addressing

The input buffer holds one unsigned word of dimension, then `k * k` entries in
row-major order, each `inputLimbs p` limbs wide. -/

/-- Byte address of limb `limb` of basis entry `(i, j)`. -/
def inputEntryAddr (p k i j limb : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * ((k * i + j) * inputLimbs p + limb + 1)

/-- Byte address of limb `limb` of output coordinate `i`. -/
def outputCoordAddr (p k a b i limb : Nat) : Nat :=
  riscvDimensionOutputBase p k + 8 * (i * outputLimbs p a b + limb)

theorem inputEntryAddr_aligned (p k i j limb : Nat) : inputEntryAddr p k i j limb % 8 = 0 := by
  unfold inputEntryAddr DIMENSION_INPUT_BASE; omega

theorem outputCoordAddr_aligned (p k a b i limb : Nat) :
    outputCoordAddr p k a b i limb % 8 = 0 := by
  unfold outputCoordAddr riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; omega

/-- A basis slot lies inside the input region. -/
theorem permits_inputEntry (image : Image) {i j limb : Nat}
    (hi : i < k) (hj : j < k) (hlimb : limb < inputLimbs p) (store : Bool) :
    (dimensionRegions p k image S a b).permits image (inputEntryAddr p k i j limb) 8 store = true := by
  refine permits_input image (by unfold inputEntryAddr; omega) ?_ store
  have hrow : k * i + j + 1 ≤ k * k := by
    have : k * (i + 1) ≤ k * k := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_succ] at this; omega
  have hslot : (k * i + j + 1) * inputLimbs p ≤ k * k * inputLimbs p :=
    Nat.mul_le_mul_right _ hrow
  rw [Nat.succ_mul] at hslot
  unfold inputEntryAddr inputBytes
  omega

/-- An output slot lies inside the output region. -/
theorem permits_outputCoord (image : Image) {i limb : Nat}
    (hi : i < k) (hlimb : limb < outputLimbs p a b) (store : Bool) :
    (dimensionRegions p k image S a b).permits image (outputCoordAddr p k a b i limb) 8 store
      = true := by
  refine permits_output image (by unfold outputCoordAddr; omega) ?_ store
  have hslot : (i + 1) * outputLimbs p a b ≤ k * outputLimbs p a b :=
    Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at hslot
  unfold outputCoordAddr outputBytes
  -- `outputBytes` is `8 * k * outputLimbs = (8 * k) * outputLimbs`, which `omega`
  -- cannot relate to the `k * outputLimbs` in `hslot`; reassociate first.
  rw [Nat.mul_assoc 8 k (outputLimbs p a b)]
  omega

end Regions

end HermiteSVP.Hoare
