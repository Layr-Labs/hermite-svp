import Submission.Input

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- An aligned doubleword access that stays inside one permitted region. -/
def usable (r : MemoryRegions) (image : Image) (address : Word) (write : Bool) : Prop :=
  r.permits image address.toNat 8 write = true ∧ accessValid address 8 = true

/-- Boolean check that `l` is the decoded program starting at instruction index `i`. -/
def decodes (image : Image) : Nat → List Instr → Bool
  | _, [] => true
  | i, x :: xs =>
    (match (image.code[i]?).bind decodeInstruction with
     | some (.base y) => decide (y = x)
     | _ => false) && decodes image (i + 1) xs

theorem decodes_cons {image : Image} {i : Nat} {x : Instr} {xs : List Instr}
    (h : decodes image i (x :: xs) = true) :
    (image.code[i]?).bind decodeInstruction = some (.base x) ∧ decodes image (i + 1) xs = true := by
  simp only [decodes, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2⟩
  revert h1
  generalize (image.code[i]?).bind decodeInstruction = d
  rcases d with _ | d
  · simp
  · cases d with
    | base y => intro h; simp only [decide_eq_true_eq] at h; rw [h]
    | word => simp
    | sraiw => simp

/-- Modeled cycles of a straight-line list of ordinary instructions. -/
def cyc (l : List Instr) : Nat := (l.map fun x => instructionCycles (.base x)).sum

theorem cyc_cons (x : Instr) (xs : List Instr) :
    cyc (x :: xs) = instructionCycles (.base x) + cyc xs := by
  simp [cyc]

theorem pc_succ (i0 : Nat) :
    BitVec.ofNat 64 (4096 + 4 * i0) + 4 = BitVec.ofNat 64 (4096 + 4 * (i0 + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4]
  omega

/-- Generic straight-line runner. `Inv` is an invariant preserved by every admitted instruction. -/
theorem core_run (r : MemoryRegions) (image : Image) (Inv : State → Prop) (ok : Instr → Prop)
    (hstep : ∀ s x, Inv s → ok x →
      ordinaryStep s (.base x) = some (execInstrBr s x) ∧
      instructionMemoryAllowed (some r) image s (.base x) = true ∧
      (execInstrBr s x).pc = s.pc + 4 ∧ Inv (execInstrBr s x)) :
    ∀ (l : List Instr) (i0 : Nat) (s : State), decodes image i0 l = true → (∀ x ∈ l, ok x) →
      i0 + l.length < 2 ^ 40 → s.pc = BitVec.ofNat 64 (4096 + 4 * i0) → Inv s →
      GuardedRuns r image s (l.foldl execInstrBr s) l.length (cyc l) ∧
      (l.foldl execInstrBr s).pc = BitVec.ofNat 64 (4096 + 4 * (i0 + l.length)) ∧
      Inv (l.foldl execInstrBr s) := by
  intro l
  induction l with
  | nil =>
    intro i0 s _ _ _ hpc hI
    exact ⟨GuardedRuns.zero r image s, by simpa using hpc, hI⟩
  | cons x xs ih =>
    intro i0 s hdec hok hb hpc hI
    obtain ⟨hx, hxs⟩ := decodes_cons hdec
    have hxok := hok x (by simp)
    obtain ⟨hstep1, hallowed, hpc1, hI1⟩ := hstep s x hI hxok
    have fetched := fetch_of_code image s i0 (.base x) (by simp at hb; omega) hpc hx
    have one := GuardedRuns.ordinary fetched hallowed hstep1
    have hpc' : (execInstrBr s x).pc = BitVec.ofNat 64 (4096 + 4 * (i0 + 1)) := by
      rw [hpc1, hpc, pc_succ]
    obtain ⟨run, hpcf, hIf⟩ := ih (i0 + 1) (execInstrBr s x) hxs
      (fun y hy => hok y (by simp [hy])) (by simp at hb ⊢; omega) hpc' hI1
    refine ⟨?_, ?_, hIf⟩
    · have := one.thenDo run
      rw [List.foldl_cons, List.length_cons, cyc_cons, Nat.add_comm xs.length 1]
      exact this
    · rw [List.foldl_cons, hpcf, List.length_cons]
      congr 2
      omega

/-! ### Instruction classes -/

def isPlain : Instr → Prop
  | .ADD .. | .SUB .. | .MUL .. | .MULH .. | .SLTU .. | .ADDI .. | .SRAI .. | .SLTIU .. => True
  | _ => False

def dstReg : Instr → Reg
  | .ADD rd _ _ | .SUB rd _ _ | .MUL rd _ _ | .MULH rd _ _ | .SLTU rd _ _
  | .ADDI rd _ _ | .SRAI rd _ _ | .SLTIU rd _ _ | .LD rd _ _ => rd
  | _ => .x0

/-- Decidable shape of a straight-line instruction that keeps `x10`: plain arithmetic or an
`x10`-based load. -/
def shapeA : Instr → Bool
  | .LD rd rs1 _ => rs1 == .x10 && rd != .x10
  | .ADD rd _ _ | .SUB rd _ _ | .MUL rd _ _ | .MULH rd _ _ | .SLTU rd _ _
  | .ADDI rd _ _ | .SRAI rd _ _ | .SLTIU rd _ _ => rd != .x10
  | _ => false

/-- Decidable shape of a register-only instruction. -/
def shapeB : Instr → Bool
  | .ADD .. | .SUB .. | .MUL .. | .MULH .. | .SLTU .. | .ADDI .. | .SRAI .. | .SLTIU .. => true
  | _ => false

def loadOffsets (l : List Instr) : List (BitVec 12) :=
  l.filterMap fun x => match x with
    | .LD _ _ off => some off
    | _ => none

/-- Loads from the input base register and register-only arithmetic that keeps it. -/
def okA (r : MemoryRegions) (image : Image) (b0 : Word) (x : Instr) : Prop :=
  shapeA x = true ∧ ∀ rd off, x = .LD rd .x10 off → usable r image (b0 + signExtend12 off) false

theorem step_plain (r : MemoryRegions) (image : Image) (s : State) (x : Instr) (h : isPlain x) :
    ordinaryStep s (.base x) = some (execInstrBr s x) ∧
    instructionMemoryAllowed (some r) image s (.base x) = true ∧
    (execInstrBr s x).pc = s.pc + 4 := by
  cases x <;> simp_all [isPlain, ordinaryStep, memoryArgumentsValid, memAccess,
    instructionMemoryAllowed, execInstrBr] <;> rfl

theorem reg_keep (s : State) (x : Instr) (rd : Reg) (h : dstReg x ≠ rd)
    (hp : isPlain x ∨ ∃ a b c, x = .LD a b c) :
    (execInstrBr s x).getReg rd = s.getReg rd := by
  rcases hp with hp | ⟨a, b, c, rfl⟩
  · cases x <;> simp_all [isPlain, dstReg, execInstrBr] <;>
      rw [MachineState.getReg_setReg_ne _ _ _ _ h]
  · simp_all [dstReg, execInstrBr]
    rw [MachineState.getReg_setReg_ne _ _ _ _ h]

theorem shapeA_cases {x : Instr} (h : shapeA x = true) :
    (∃ rd off, x = .LD rd .x10 off ∧ rd ≠ .x10) ∨ (isPlain x ∧ dstReg x ≠ .x10) := by
  cases x <;> simp_all [shapeA, isPlain, dstReg]

theorem stepA (r : MemoryRegions) (image : Image) (b0 : Word) (s : State) (x : Instr)
    (h : okA r image b0 x) (hb : s.getReg .x10 = b0) :
    ordinaryStep s (.base x) = some (execInstrBr s x) ∧
    instructionMemoryAllowed (some r) image s (.base x) = true ∧
    (execInstrBr s x).pc = s.pc + 4 ∧ (execInstrBr s x).getReg .x10 = b0 := by
  obtain ⟨hs, hu⟩ := h
  rcases shapeA_cases hs with ⟨rd, off, rfl, h2⟩ | ⟨hp, hd⟩
  · have h3 := hu rd off rfl
    have hacc : accessValid (s.getReg .x10 + signExtend12 off) 8 = true := by rw [hb]; exact h3.2
    have hperm : r.permits image (s.getReg .x10 + signExtend12 off).toNat 8 false = true := by
      rw [hb]; exact h3.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ordinaryStep, memoryArgumentsValid, memAccess, hacc]
    · simp only [instructionMemoryAllowed, memAccess]
      exact hperm
    · simp [execInstrBr]
      rfl
    · simp only [execInstrBr, MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_ne _ _ _ _ h2, hb]
  · obtain ⟨h1, h2, h3⟩ := step_plain r image s x hp
    exact ⟨h1, h2, h3, (reg_keep s x .x10 hd (Or.inl hp)).trans hb⟩

theorem step_B (r : MemoryRegions) (image : Image) (s : State) (x : Instr) (h : shapeB x = true) :
    ordinaryStep s (.base x) = some (execInstrBr s x) ∧
    instructionMemoryAllowed (some r) image s (.base x) = true ∧
    (execInstrBr s x).pc = s.pc + 4 ∧ True := by
  have hp : isPlain x := by cases x <;> simp_all [shapeB, isPlain]
  obtain ⟨a, b, c⟩ := step_plain r image s x hp
  exact ⟨a, b, c, trivial⟩

/-! ### Register-file semantics of straight-line code -/

def upd (f : Reg → Word) (rd : Reg) (v : Word) : Reg → Word :=
  fun r => if rd = .x0 then f r else if r = rd then v else f r

theorem getReg_setReg_upd (s : State) (rd : Reg) (v : Word) (r : Reg) :
    (s.setReg rd v).getReg r = upd s.getReg rd v r := by
  by_cases h0 : rd = .x0
  · subst h0
    simp [upd, MachineState.setReg]
  · by_cases hr : r = rd
    · subst hr
      rw [MachineState.getReg_setReg_eq h0]
      simp [upd, h0]
    · rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
      simp [upd, h0, hr]

def evalI (m : Word → Word) (f : Reg → Word) : Instr → (Reg → Word)
  | .ADD rd a b => upd f rd (f a + f b)
  | .SUB rd a b => upd f rd (f a - f b)
  | .MUL rd a b => upd f rd (f a * f b)
  | .MULH rd a b => upd f rd (rv64_mulh (f a) (f b))
  | .SLTU rd a b => upd f rd (if BitVec.ult (f a) (f b) then 1 else 0)
  | .ADDI rd a i => upd f rd (f a + signExtend12 i)
  | .SRAI rd a h => upd f rd (BitVec.sshiftRight (f a) h.toNat)
  | .SLTIU rd a i => upd f rd (if BitVec.ult (f a) (signExtend12 i) then 1 else 0)
  | .LD rd a off => upd f rd (m (f a + signExtend12 off))
  | _ => f

def isEv (x : Instr) : Prop := isPlain x ∨ ∃ rd rs off, x = .LD rd rs off

theorem exec_eval (s : State) (x : Instr) (h : isEv x) :
    (execInstrBr s x).getReg = evalI s.getMem s.getReg x ∧ (execInstrBr s x).getMem = s.getMem := by
  constructor
  · funext r
    rcases h with h | ⟨rd, rs, off, rfl⟩
    · cases x <;> simp_all [isPlain, execInstrBr, evalI, getReg_setReg_upd]
    · simp [execInstrBr, evalI, getReg_setReg_upd]
  · funext a
    rcases h with h | ⟨rd, rs, off, rfl⟩
    · cases x <;> simp_all [isPlain, execInstrBr]
    · simp [execInstrBr]

theorem foldl_eval (l : List Instr) (hl : ∀ x ∈ l, isEv x) (s : State) :
    (l.foldl execInstrBr s).getReg = l.foldl (evalI s.getMem) s.getReg ∧
      (l.foldl execInstrBr s).getMem = s.getMem := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := exec_eval s x (hl x (by simp))
    obtain ⟨i1, i2⟩ := ih (fun y hy => hl y (by simp [hy])) (execInstrBr s x)
    rw [List.foldl_cons, List.foldl_cons, i1, i2, h1, h2]
    exact ⟨rfl, rfl⟩

theorem isEv_of_shapeA {x : Instr} (h : shapeA x = true) : isEv x := by
  rcases shapeA_cases h with ⟨rd, off, rfl, _⟩ | ⟨hp, _⟩
  · exact Or.inr ⟨_, _, _, rfl⟩
  · exact Or.inl hp

theorem isEv_of_shapeB {x : Instr} (h : shapeB x = true) : isEv x := by
  left
  cases x <;> simp_all [shapeB, isPlain]

/-- Everything we need about a load/arithmetic segment. -/
theorem seg_A (r : MemoryRegions) (image : Image) (b0 : Word) (l : List Instr) (i0 : Nat) (s : State)
    (hshape : l.all shapeA = true)
    (hld : ∀ off ∈ loadOffsets l, usable r image (b0 + signExtend12 off) false)
    (hdec : decodes image i0 l = true)
    (hb : i0 + l.length < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * i0))
    (hx : s.getReg .x10 = b0) :
    GuardedRuns r image s (l.foldl execInstrBr s) l.length (cyc l) ∧
      (l.foldl execInstrBr s).pc = BitVec.ofNat 64 (4096 + 4 * (i0 + l.length)) ∧
      (l.foldl execInstrBr s).getReg = l.foldl (evalI s.getMem) s.getReg ∧
      (l.foldl execInstrBr s).getMem = s.getMem := by
  have hall : ∀ x ∈ l, shapeA x = true := fun x hx => List.all_eq_true.mp hshape x hx
  have hok : ∀ x ∈ l, okA r image b0 x := by
    intro x hxl
    refine ⟨hall x hxl, ?_⟩
    rintro rd off rfl
    apply hld
    simp only [loadOffsets, List.mem_filterMap]
    exact ⟨_, hxl, rfl⟩
  obtain ⟨h1, h2, _⟩ := core_run r image (fun q => q.getReg .x10 = b0) (okA r image b0)
    (fun q x hq hx => stepA r image b0 q x hx hq) l i0 s hdec hok hb hpc hx
  obtain ⟨e1, e2⟩ := foldl_eval l (fun x hx => isEv_of_shapeA (hall x hx)) s
  exact ⟨h1, h2, e1, e2⟩

/-- Register-only segment. -/
theorem seg_B (r : MemoryRegions) (image : Image) (l : List Instr) (i0 : Nat) (s : State)
    (hshape : l.all shapeB = true)
    (hdec : decodes image i0 l = true)
    (hb : i0 + l.length < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * i0)) :
    GuardedRuns r image s (l.foldl execInstrBr s) l.length (cyc l) ∧
      (l.foldl execInstrBr s).pc = BitVec.ofNat 64 (4096 + 4 * (i0 + l.length)) ∧
      (l.foldl execInstrBr s).getReg = l.foldl (evalI s.getMem) s.getReg ∧
      (l.foldl execInstrBr s).getMem = s.getMem := by
  have hall : ∀ x ∈ l, shapeB x = true := fun x hx => List.all_eq_true.mp hshape x hx
  obtain ⟨h1, h2, _⟩ := core_run r image (fun _ => True) (fun x => shapeB x = true)
    (fun q x _ hx => step_B r image q x hx) l i0 s hdec hall hb hpc trivial
  obtain ⟨e1, e2⟩ := foldl_eval l (fun x hx => isEv_of_shapeB (hall x hx)) s
  exact ⟨h1, h2, e1, e2⟩

/-! ### Halting -/

/-- From `u`, execution halts successfully in `steps` ordinary instructions and `cycles` cycles
before the final `ECALL`, with `fin` as the halting state. -/
def HaltsAt (r : MemoryRegions) (image : Image) (u : State) (steps cycles : Nat) (fin : State) :
    Prop :=
  ∀ extra, execute image (steps + (extra + 1)) u (some r) =
    { exit := .success, state := fin, cycles := cycles + 1 }

theorem HaltsAt.of_run {r : MemoryRegions} {image : Image} {s u fin : State} {n c m c' : Nat}
    (run : GuardedRuns r image s u n c) (h : HaltsAt r image u m c' fin) :
    HaltsAt r image s (n + m) (c + c') fin := by
  intro extra
  rw [show n + m + (extra + 1) = n + (m + (extra + 1)) by omega, run, h extra]
  simp [Execution.charge, Nat.add_assoc]

theorem HaltsAt.ecall {r : MemoryRegions} {image : Image} {u : State}
    (fetched : fetch image u = some (.base .ECALL)) (h5 : u.getReg .x5 = 1)
    (h10 : u.getReg .x10 = 0) : HaltsAt r image u 0 0 u := by
  intro extra
  rw [Nat.zero_add]
  exact execute_guarded_halt_success r image u extra fetched h5 h10

theorem HaltsAt.exec {r : MemoryRegions} {image : Image} {u fin : State} {n c W : Nat}
    (h : HaltsAt r image u n c fin) (hW : n + 1 ≤ W) :
    execute image W u (some r) = { exit := .success, state := fin, cycles := c + 1 } := by
  have := h (W - n - 1)
  rwa [show n + (W - n - 1 + 1) = W by omega] at this

/-! ### Branches and stores -/

theorem fetch_ok {image : Image} {s : State} {i0 : Nat} {x : Instruction}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * i0)) (hb : i0 < 2 ^ 40)
    (hdec : (image.code[i0]?).bind decodeInstruction = some x) : fetch image s = some x :=
  fetch_of_code image s i0 x hb hpc hdec

theorem bne_run {r : MemoryRegions} {image : Image} {s t : State} {a b : Reg} {off : BitVec 13}
    {i0 : Nat} (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * i0)) (hb : i0 < 2 ^ 40)
    (hdec : (image.code[i0]?).bind decodeInstruction = some (.base (.BNE a b off)))
    (ht : execInstrBr s (.BNE a b off) = t) : GuardedRuns r image s t 1 1 := by
  subst ht
  apply GuardedRuns.ordinary (fetch_ok hpc hb hdec)
  · simp [instructionMemoryAllowed, memAccess]
  · simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem beq_run {r : MemoryRegions} {image : Image} {s t : State} {a b : Reg} {off : BitVec 13}
    {i0 : Nat} (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * i0)) (hb : i0 < 2 ^ 40)
    (hdec : (image.code[i0]?).bind decodeInstruction = some (.base (.BEQ a b off)))
    (ht : execInstrBr s (.BEQ a b off) = t) : GuardedRuns r image s t 1 1 := by
  subst ht
  apply GuardedRuns.ordinary (fetch_ok hpc hb hdec)
  · simp [instructionMemoryAllowed, memAccess]
  · simp [ordinaryStep, memoryArgumentsValid, memAccess]

theorem sd_run {r : MemoryRegions} {image : Image} {s : State} {rs : Reg} {off : BitVec 12}
    {i0 : Nat} (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * i0)) (hb : i0 < 2 ^ 40)
    (hdec : (image.code[i0]?).bind decodeInstruction = some (.base (.SD .x11 rs off)))
    (hu : usable r image (s.getReg .x11 + signExtend12 off) true) :
    GuardedRuns r image s (execInstrBr s (.SD .x11 rs off)) 1 1 := by
  apply GuardedRuns.ordinary (fetch_ok hpc hb hdec)
  · simp only [instructionMemoryAllowed, memAccess]
    exact hu.1
  · simp only [ordinaryStep, memoryArgumentsValid, memAccess]
    simp [hu.2]

end HermiteSVP.Cramer
