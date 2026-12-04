import RiscvCandidate.PivotFoldCode
import RiscvCandidate.LazyMath

/-!
Machine segments of the lazy coefficient catch-up (image words 4437..4563), part A:
the sweep-entry stub `S0` (4437..4441), the pending-term append `APP` (4442..4454), the
catch-up entry and its setup (4455..4480), and the zero-fill loop (4481..4483).
-/
namespace HermiteSVP.RiscvCandidate.Lazy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv Axpy
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem workSlot_val (i : Nat) : workSlot i = BitVec.ofNat 64 (1048576 + 4096 * i) := by
  unfold workSlot indexedSlot Program.basisBase; rfl

theorem lui526 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (526 : BitVec 20) <<< 12) = workSlot 270 := by
  rw [workSlot_val]; decide

/-- The pending list lives in slot 270: the count at offset 0, entry `r` at `16 + 16·r`
(the negated quotient) and `24 + 16·r` (the base slot of the source row). -/
def listAddr (off : Nat) : BitVec 64 := wordAddress (workSlot 270) off

theorem listAddr_zero : listAddr 0 = workSlot 270 := by unfold listAddr; exact wordAddress_zero _

theorem listAddr_ne (p q : Nat) (hp : p < 4096) (hq : q < 4096) (h : p ≠ q) : listAddr p ≠ listAddr q := by
  unfold listAddr wordAddress
  rw [workSlot_val]
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

theorem listAddr_tAddr (p T x : Nat) (hp : p < 4096) (hT : T < 288) (hT' : T ≠ 270) (hx : x ≤ 400) :
    listAddr p ≠ tAddr T x := by
  unfold listAddr tAddr
  exact (slots_ne 270 T p (16 + 8 * x) (by decide) hT hp (by omega) (Ne.symm hT'))

theorem rowSlot_val (j : Nat) (hj : j < 8) :
    (BitVec.ofNat 64 j <<< (15 : BitVec 6).toNat) + 1310720#64 = workSlot (64 + 8 * j) := by
  rw [workSlot_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (15 : BitVec 6).toNat = 15 from rfl, Nat.shiftLeft_eq]
  omega

/-! ### Sweep-entry stub `S0` (4437..4441) -/

def s0Instructions : List Instr :=
  [.ADDI .x20 .x19 (BitVec.ofInt 12 (-1)), .LUI .x15 526, .SD .x15 .x0 0, .ADDI .x24 .x20 1]
def s0End (state : State) : State := s0Instructions.foldl execInstrBr state

theorem s0End_fields (state : State) (k : Nat) (kpos : 0 < k) (hk : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4437))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) :
    (s0End state).pc = BitVec.ofNat 64 (4096 + 4 * 4441) ∧
    (s0End state).getReg .x20 = BitVec.ofNat 64 (k - 1) ∧
    (s0End state).getReg .x24 = BitVec.ofNat 64 k ∧
    (∀ address, (s0End state).getMem address =
      if address = workSlot 270 then 0#64 else state.getMem address) ∧
    (∀ reg, reg ≠ .x15 → reg ≠ .x20 → reg ≠ .x24 → (s0End state).getReg reg = state.getReg reg) := by
  have m1 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofInt 64 (-1) := by decide
  have dec : BitVec.ofNat 64 k + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (k - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (BitVec.ofInt 64 (-1)).toNat = 2^64 - 1 by decide]
    omega
  simp only [s0End, s0Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, rk, lui526, ext0, BitVec.add_zero, reg_zero, m1, dec]
  have one : signExtend12 (1 : BitVec 12) = 1#64 := by decide
  refine ⟨by bv_omega, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try exact True.intro
  · rw [one]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · intro reg h15 h20 h24; cases reg <;> simp_all [reg_zero]

theorem run_s0 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4437)) :
    Runs Program.image state (s0End state) 4 4 := by
  apply run_path s0Instructions [4437,4438,4439,4440] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [s0Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    all_goals try rfl
    · refine store_valid _ _ _ _ 270 0 (by decide) (by decide) (by decide) ?_
      simp [s0Instructions, execInstrBr, reg_set, ext0', wordAddress]
      rw [workSlot_val]
  · intro i; fin_cases i <;> rfl

/-- From 4437 (entered by the jump at 175) to the probe at 2194: `x20 = k-1`, `x24 = k`,
the pending count is zero. -/
theorem run_sweepEntry (state : State) (k : Nat) (kpos : 0 < k) (hk : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4437))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) :
    ∃ finish, Runs Program.image state finish 5 5 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 2194) ∧
      finish.getReg .x20 = BitVec.ofNat 64 (k - 1) ∧
      finish.getReg .x24 = BitVec.ofNat 64 k ∧
      (∀ address, finish.getMem address =
        if address = workSlot 270 then 0#64 else state.getMem address) ∧
      (∀ reg, reg ≠ .x15 → reg ≠ .x20 → reg ≠ .x24 → finish.getReg reg = state.getReg reg) := by
  obtain ⟨p1, x20, x24, mem, regs⟩ := s0End_fields state k kpos hk pc rk
  have runJ := run_jal0 (s0End state) 4441 (BitVec.ofInt 21 (-8988)) p1 (by decide) rfl
  refine ⟨_, (run_s0 state pc).thenDo runJ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jal0_pc, p1]; decide
  · rw [jal0_regs, x20]
  · rw [jal0_regs, x24]
  · intro a; rw [jal0_mem, mem]
  · intro reg a b c; rw [jal0_regs, regs reg a b c]

/-! ### Append a pending term `APP` (4442..4454) -/

def appInstructions : List Instr :=
  [.LUI .x15 526, .LD .x13 .x15 0, .ADDI .x11 .x13 1, .SD .x15 .x11 0, .SLLI .x14 .x13 4,
   .ADD .x14 .x14 .x15, .SUB .x12 .x0 .x16, .SD .x14 .x12 16, .SLLI .x12 .x20 15, .LUI .x11 320,
   .ADD .x12 .x12 .x11, .SD .x14 .x12 24]
def appEnd (state : State) : State := appInstructions.foldl execInstrBr state

theorem entryAddr (R off : Nat) (imm : BitVec 12) (hR : R < 8) (hoff : off < 32)
    (hext : signExtend12 imm = BitVec.ofNat 64 off) :
    (BitVec.ofNat 64 R <<< (4 : BitVec 6).toNat) + workSlot 270 + signExtend12 imm =
      listAddr (off + 16 * R) := by
  unfold listAddr wordAddress
  rw [hext, workSlot_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (4 : BitVec 6).toNat = 4 from rfl, Nat.shiftLeft_eq]
  omega

theorem appEnd_fields (state : State) (R j : Nat) (w : BitVec 64) (hR : R < 8) (hj : j < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4442))
    (r16 : state.getReg .x16 = w) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (mR : state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    (appEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4454) ∧
    (∀ address, (appEnd state).getMem address =
      if address = listAddr (24 + 16 * R) then workSlot (64 + 8 * j)
      else if address = listAddr (16 + 16 * R) then -w
      else if address = listAddr 0 then BitVec.ofNat 64 (R + 1)
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (appEnd state).getReg reg = state.getReg reg) := by
  have e16 := entryAddr R 16 16 hR (by decide) (by decide)
  have e24 := entryAddr R 24 24 hR (by decide) (by decide)
  have rs := rowSlot_val j hj
  have one : signExtend12 (1 : BitVec 12) = 1#64 := by decide
  have inc : BitVec.ofNat 64 R + 1#64 = BitVec.ofNat 64 (R + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [appEnd, appInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, r16, r20, lui526, lui320, ext0, BitVec.add_zero, mR, reg_zero, e16, e24, rs,
    one, inc, BitVec.zero_sub, listAddr_zero]
  refine ⟨by decide, fun _ => trivial, ?_⟩
  intro reg h11 h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

def app1Instructions : List Instr :=
  [.LUI .x15 526, .LD .x13 .x15 0, .ADDI .x11 .x13 1, .SD .x15 .x11 0, .SLLI .x14 .x13 4,
   .ADD .x14 .x14 .x15]
def app2Instructions : List Instr :=
  [.SUB .x12 .x0 .x16, .SD .x14 .x12 16]
def app3Instructions : List Instr :=
  [.SLLI .x12 .x20 15, .LUI .x11 320, .ADD .x12 .x12 .x11]

theorem app1_fields (state : State) (R : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4442))
    (mR : state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    (app1Instructions.foldl execInstrBr state).pc = BitVec.ofNat 64 (4096 + 4 * 4448) ∧
    (app1Instructions.foldl execInstrBr state).getReg .x14 =
      (BitVec.ofNat 64 R <<< (4 : BitVec 6).toNat) + workSlot 270 := by
  simp only [app1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, lui526, ext0, BitVec.add_zero, mR, reg_zero]
  exact ⟨by decide, trivial⟩

theorem run_app1 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4442)) :
    Runs Program.image state (app1Instructions.foldl execInstrBr state) 6 6 := by
  apply run_path app1Instructions [4442,4443,4444,4445,4446,4447] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [app1Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · refine load_valid _ _ _ _ 270 0 (by decide) (by decide) (by decide) ?_
      simp [app1Instructions, execInstrBr, reg_set, ext0', wordAddress]
      rw [workSlot_val]
    · rfl
    · refine store_valid _ _ _ _ 270 0 (by decide) (by decide) (by decide) ?_
      simp [app1Instructions, execInstrBr, reg_set, ext0', wordAddress]
      rw [workSlot_val]
    · rfl
    · rfl
  · intro i; fin_cases i <;> rfl

theorem run_app2 (s1 : State) (R : Nat) (hR : R < 8) (p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4448))
    (x14 : s1.getReg .x14 = (BitVec.ofNat 64 R <<< (4 : BitVec 6).toNat) + workSlot 270) :
    Runs Program.image s1 (app2Instructions.foldl execInstrBr s1) 2 2 := by
  have e16 := entryAddr R 16 16 hR (by decide) (by decide)
  apply run_path app2Instructions [4448,4449] s1 rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [app2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, p1] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · refine store_valid _ _ _ _ 270 (16 + 16 * R) (by decide) (by omega) (by omega) ?_
      simp [app2Instructions, execInstrBr, reg_set, x14]
      exact e16
  · intro i; fin_cases i <;> rfl

theorem run_app3 (s2 : State) (p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4450)) :
    Runs Program.image s2 (app3Instructions.foldl execInstrBr s2) 3 3 := by
  apply run_path app3Instructions [4450,4451,4452] s2 rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [app3Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, p2] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_app4 (s3 : State) (R : Nat) (hR : R < 8) (p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4453))
    (x14 : s3.getReg .x14 = (BitVec.ofNat 64 R <<< (4 : BitVec 6).toNat) + workSlot 270) :
    Runs Program.image s3 (execInstrBr s3 (.SD .x14 .x12 24)) 1 1 := by
  have e24 := entryAddr R 24 24 hR (by decide) (by decide)
  exact Runs.ordinary (fetch_fast Program.image s3 4453 (.base (.SD .x14 .x12 24)) (by decide) p3 rfl)
    (store_valid _ _ _ _ 270 (24 + 16 * R) (by decide) (by omega) (by omega) (by rw [x14]; exact e24))

theorem app2_fields (s1 : State) (p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4448)) :
    (app2Instructions.foldl execInstrBr s1).pc = BitVec.ofNat 64 (4096 + 4 * 4450) ∧
    (app2Instructions.foldl execInstrBr s1).getReg .x14 = s1.getReg .x14 := by
  simp only [app2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr,
    pc_set, reg_pc, reg_set, reg_setMem, pc_setMem, reduceCtorEq, ↓reduceIte, p1]
  exact ⟨by bv_omega, trivial⟩

theorem app3_fields (s2 : State) (p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4450)) :
    (app3Instructions.foldl execInstrBr s2).pc = BitVec.ofNat 64 (4096 + 4 * 4453) ∧
    (app3Instructions.foldl execInstrBr s2).getReg .x14 = s2.getReg .x14 := by
  simp only [app3Instructions, List.foldl_cons, List.foldl_nil, execInstrBr,
    pc_set, reg_pc, reg_set, reduceCtorEq, ↓reduceIte, p2]
  exact ⟨by bv_omega, trivial⟩

theorem run_app (state : State) (R : Nat) (hR : R < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4442))
    (mR : state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    Runs Program.image state (appEnd state) 12 12 := by
  obtain ⟨p1, x14⟩ := app1_fields state R pc mR
  obtain ⟨p2, x2⟩ := app2_fields _ p1
  obtain ⟨p3, x3⟩ := app3_fields _ p2
  have e : appEnd state = execInstrBr ((app3Instructions.foldl execInstrBr
      (app2Instructions.foldl execInstrBr (app1Instructions.foldl execInstrBr state)))) (.SD .x14 .x12 24) := rfl
  rw [e]
  exact (((run_app1 state pc).thenDo (run_app2 _ R hR p1 x14)).thenDo (run_app3 _ p2)).thenDo
    (run_app4 _ R hR p3 (by rw [x3, x2, x14]))

/-- `APP` from 4442 to the column exit 288. -/
theorem run_append (state : State) (R j : Nat) (w : BitVec 64) (hR : R < 8) (hj : j < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4442))
    (r16 : state.getReg .x16 = w) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (mR : state.getMem (workSlot 270) = BitVec.ofNat 64 R) :
    ∃ finish, Runs Program.image state finish 13 13 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 288) ∧
      (∀ address, finish.getMem address =
        if address = listAddr (24 + 16 * R) then workSlot (64 + 8 * j)
        else if address = listAddr (16 + 16 * R) then -w
        else if address = listAddr 0 then BitVec.ofNat 64 (R + 1)
        else state.getMem address) ∧
      (∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
        finish.getReg reg = state.getReg reg) := by
  obtain ⟨p1, mem, regs⟩ := appEnd_fields state R j w hR hj pc r16 r20 mR
  have runJ := run_jal0 (appEnd state) 4454 (BitVec.ofInt 21 (-16664)) p1 (by decide) rfl
  refine ⟨_, (run_app state R hR pc mR).thenDo runJ, ?_, ?_, ?_⟩
  · rw [jal0_pc, p1]; decide
  · intro a; rw [jal0_mem, mem]
  · intro reg a b c d e; rw [jal0_regs, regs reg a b c d e]

/-! ### Single memory steps -/

theorem run_ld1 (st : State) (idx : Nat) (rd rs : Reg) (off : BitVec 12) (slot offset : Nat)
    (hidx : idx < 2 ^ 40) (hs : slot < 288) (al : offset % 8 = 0) (room : offset + 8 ≤ 4096)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (dec : (fastCode idx).bind decodeInstruction = some (.base (.LD rd rs off)))
    (addr : st.getReg rs + signExtend12 off = wordAddress (workSlot slot) offset) :
    Runs Program.image st (execInstrBr st (.LD rd rs off)) 1 1 :=
  Runs.ordinary (fetch_fast Program.image st idx _ hidx pc dec) (load_valid st rd rs off slot offset hs al room addr)

theorem run_sd1 (st : State) (idx : Nat) (rs1 rs2 : Reg) (off : BitVec 12) (slot offset : Nat)
    (hidx : idx < 2 ^ 40) (hs : slot < 288) (al : offset % 8 = 0) (room : offset + 8 ≤ 4096)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (dec : (fastCode idx).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (addr : st.getReg rs1 + signExtend12 off = wordAddress (workSlot slot) offset) :
    Runs Program.image st (execInstrBr st (.SD rs1 rs2 off)) 1 1 :=
  Runs.ordinary (fetch_fast Program.image st idx _ hidx pc dec) (store_valid st rs1 rs2 off slot offset hs al room addr)

theorem ld_fields (st : State) (rd rs : Reg) (off : BitVec 12) (h0 : rd ≠ .x0) :
    (execInstrBr st (.LD rd rs off)).pc = st.pc + 4 ∧
    (execInstrBr st (.LD rd rs off)).getReg rd = st.getMem (st.getReg rs + signExtend12 off) ∧
    (∀ reg, reg ≠ rd → (execInstrBr st (.LD rd rs off)).getReg reg = st.getReg reg) ∧
    (∀ a, (execInstrBr st (.LD rd rs off)).getMem a = st.getMem a) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  all_goals try trivial
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

theorem sd_fields (st : State) (rs1 rs2 : Reg) (off : BitVec 12) :
    (execInstrBr st (.SD rs1 rs2 off)).pc = st.pc + 4 ∧
    (∀ reg, (execInstrBr st (.SD rs1 rs2 off)).getReg reg = st.getReg reg) ∧
    (∀ a, (execInstrBr st (.SD rs1 rs2 off)).getMem a =
      if a = st.getReg rs1 + signExtend12 off then st.getReg rs2 else st.getMem a) := by
  simp only [execInstrBr, pc_set, reg_pc, mem_pc, reg_setMem, mem_set]
  exact ⟨trivial, fun _ => trivial, fun _ => trivial⟩

theorem pc_step (i : Nat) : BitVec.ofNat 64 (4096 + 4 * i) + 4 = BitVec.ofNat 64 (4096 + 4 * (i + 1)) := by
  rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1

/-! ### Catch-up entry (4455..4457) -/

def cu0Instructions : List Instr := [.LUI .x16 526, .LD .x17 .x16 0]

theorem cu0_fields (st : State) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4455)) :
    (cu0Instructions.foldl execInstrBr st).pc = BitVec.ofNat 64 (4096 + 4 * 4457) ∧
    (cu0Instructions.foldl execInstrBr st).getReg .x16 = workSlot 270 ∧
    (cu0Instructions.foldl execInstrBr st).getReg .x17 = st.getMem (workSlot 270) ∧
    (∀ reg, reg ≠ .x16 → reg ≠ .x17 → (cu0Instructions.foldl execInstrBr st).getReg reg = st.getReg reg) ∧
    (∀ a, (cu0Instructions.foldl execInstrBr st).getMem a = st.getMem a) := by
  simp only [cu0Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, lui526, ext0, BitVec.add_zero,
    reg_zero]
  refine ⟨by bv_omega, trivial, trivial, ?_, fun _ => trivial⟩
  intro reg a b; cases reg <;> simp_all [reg_zero]

theorem run_cu0 (st : State) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4455)) :
    Runs Program.image st (cu0Instructions.foldl execInstrBr st) 2 2 := by
  apply run_path cu0Instructions [4455,4456] st rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cu0Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · rfl
    · refine load_valid _ _ _ _ 270 0 (by decide) (by decide) (by decide) ?_
      simp [cu0Instructions, execInstrBr, reg_set, ext0', wordAddress]
      rw [workSlot_val]
  · intro i; fin_cases i <;> rfl

/-! ### Catch-up setup (4458..4479) -/

def su1Instructions : List Instr :=
  [.SLLI .x17 .x17 4, .ADD .x17 .x17 .x16, .ADDI .x16 .x16 16, .ADDI .x17 .x17 16,
   .SLLI .x22 .x20 12, .SLLI .x10 .x19 15, .ADD .x10 .x10 .x22, .LUI .x15 320, .ADD .x10 .x10 .x15]

theorem cslot (k c : Nat) (hk : k < 8) (hc : c < 8) :
    (BitVec.ofNat 64 k <<< (15 : BitVec 6).toNat) + BitVec.ofNat 64 (4096 * c) +
      1310720#64 = workSlot (64 + 8 * k + c) := by
  rw [workSlot_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (15 : BitVec 6).toNat = 15 from rfl, Nat.shiftLeft_eq]
  omega

theorem rowOff (c : Nat) (hc : c < 8) :
    BitVec.ofNat 64 c <<< (12 : BitVec 6).toNat = BitVec.ofNat 64 (4096 * c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (12 : BitVec 6).toNat = 12 from rfl, Nat.shiftLeft_eq]
  omega

theorem rowSlot_add (j c : Nat) (hj : j < 8) (hc : c < 8) :
    workSlot (64 + 8 * j) + BitVec.ofNat 64 (4096 * c) = workSlot (64 + 8 * j + c) := by
  rw [workSlot_val, workSlot_val]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem su1_fields (st : State) (R k c : Nat) (hR : R < 8) (hk : k < 8) (hc : c < 8)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4458))
    (r16 : st.getReg .x16 = workSlot 270) (r17 : st.getReg .x17 = BitVec.ofNat 64 R)
    (r19 : st.getReg .x19 = BitVec.ofNat 64 k) (r20 : st.getReg .x20 = BitVec.ofNat 64 c) :
    (su1Instructions.foldl execInstrBr st).pc = BitVec.ofNat 64 (4096 + 4 * 4467) ∧
    (su1Instructions.foldl execInstrBr st).getReg .x16 = listAddr 16 ∧
    (su1Instructions.foldl execInstrBr st).getReg .x17 = listAddr (16 + 16 * R) ∧
    (su1Instructions.foldl execInstrBr st).getReg .x22 = BitVec.ofNat 64 (4096 * c) ∧
    (su1Instructions.foldl execInstrBr st).getReg .x10 = workSlot (64 + 8 * k + c) ∧
    (∀ reg, reg ≠ .x10 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 → reg ≠ .x22 →
      (su1Instructions.foldl execInstrBr st).getReg reg = st.getReg reg) ∧
    (∀ a, (su1Instructions.foldl execInstrBr st).getMem a = st.getMem a) := by
  have e16 := entryAddr R 16 16 hR (by decide) (by decide)
  have l16 : workSlot 270 + signExtend12 16 = listAddr 16 := by
    unfold listAddr wordAddress; rfl
  have cs := cslot k c hk hc
  have ro := rowOff c hc
  simp only [su1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r16, r17, r19, r20, lui320,
    reg_zero, e16, l16, cs, ro]
  refine ⟨by bv_omega, trivial, trivial, trivial, trivial, ?_, fun _ => trivial⟩
  intro reg a b c d e; cases reg <;> simp_all [reg_zero]

theorem run_su1 (st : State) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4458)) :
    Runs Program.image st (su1Instructions.foldl execInstrBr st) 9 9 := by
  apply run_path su1Instructions [4458,4459,4460,4461,4462,4463,4464,4465,4466] st rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [su1Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def su2Instructions : List Instr :=
  [.SLLI .x13 .x20 5, .ADD .x13 .x13 .x20, .SLLI .x14 .x20 1, .ADD .x13 .x13 .x14,
   .ADDI .x13 .x13 94, .SRLI .x13 .x13 5, .ADDI .x6 .x10 16, .SLLI .x13 .x13 3, .ADD .x14 .x6 .x13,
   .SLLI .x12 .x12 3, .ADD .x12 .x6 .x12]

/-- The catch-up width: `Nc = ⌊(35c+94)/32⌋` limbs. -/
def ncw (c : Nat) : Nat := (35 * c + 94) / 32

theorem ncWord (c : Nat) (hc : c < 8) :
    (BitVec.ofNat 64 c <<< (5 : BitVec 6).toNat + BitVec.ofNat 64 c + BitVec.ofNat 64 c <<< (1 : BitVec 6).toNat +
      signExtend12 94) >>> (5 : BitVec 6).toNat = BitVec.ofNat 64 (ncw c) := by
  unfold ncw
  interval_cases c <;> decide

theorem tAddr_shl (T n : Nat) (hn : n ≤ 400) :
    tAddr T 0 + BitVec.ofNat 64 n <<< (3 : BitVec 6).toNat = tAddr T n := by
  unfold tAddr wordAddress
  rw [show (3 : BitVec 6).toNat = 3 from rfl, shl_ofNat n 3 (by norm_num; omega)]
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega

theorem tAddr0' (T : Nat) : workSlot T + signExtend12 16 = tAddr T 0 := by unfold tAddr wordAddress; rfl

theorem su2_fields (st : State) (T c LT : Nat) (hc : c < 8) (hLT : LT ≤ 400)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4469))
    (r10 : st.getReg .x10 = workSlot T) (r12 : st.getReg .x12 = BitVec.ofNat 64 LT)
    (r20 : st.getReg .x20 = BitVec.ofNat 64 c) :
    (su2Instructions.foldl execInstrBr st).pc = BitVec.ofNat 64 (4096 + 4 * 4480) ∧
    (su2Instructions.foldl execInstrBr st).getReg .x6 = tAddr T 0 ∧
    (su2Instructions.foldl execInstrBr st).getReg .x14 = tAddr T (ncw c) ∧
    (su2Instructions.foldl execInstrBr st).getReg .x12 = tAddr T LT ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (su2Instructions.foldl execInstrBr st).getReg reg = st.getReg reg) ∧
    (∀ a, (su2Instructions.foldl execInstrBr st).getMem a = st.getMem a) := by
  have nw := ncWord c hc
  have hn : ncw c ≤ 400 := by unfold ncw; omega
  have t1 := tAddr_shl T (ncw c) hn
  have t2 := tAddr_shl T LT hLT
  simp only [su2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r12, r20,
    reg_zero, nw, tAddr0', t1, t2]
  refine ⟨by bv_omega, trivial, trivial, trivial, ?_, fun _ => trivial⟩
  intro reg a b c d; cases reg <;> simp_all [reg_zero]

theorem run_su2 (st : State) (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * 4469)) :
    Runs Program.image st (su2Instructions.foldl execInstrBr st) 11 11 := by
  apply run_path su2Instructions [4469,4470,4471,4472,4473,4474,4475,4476,4477,4478,4479] st rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [su2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Zero fill (4480..4483) -/

theorem addi_fields (st : State) (rd rs : Reg) (imm : BitVec 12) (h0 : rd ≠ .x0) :
    (execInstrBr st (.ADDI rd rs imm)).pc = st.pc + 4 ∧
    (execInstrBr st (.ADDI rd rs imm)).getReg rd = st.getReg rs + signExtend12 imm ∧
    (∀ reg, reg ≠ rd → (execInstrBr st (.ADDI rd rs imm)).getReg reg = st.getReg reg) ∧
    (∀ a, (execInstrBr st (.ADDI rd rs imm)).getMem a = st.getMem a) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, fun _ => ?_⟩
  all_goals try trivial
  · simp [h0]
  · intro reg h; simp [h]; intro e; subst e; rfl

theorem run_alu1 (st : State) (idx : Nat) (ins : Instr) (hidx : idx < 2 ^ 40)
    (pc : st.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (dec : (fastCode idx).bind decodeInstruction = some (.base ins))
    (safe : ordinaryStep st (.base ins) = some (execInstrBr st ins))
    (cost : instructionCycles (.base ins) = 1) :
    Runs Program.image st (execInstrBr st ins) 1 1 := by
  have h := Runs.ordinary (fetch_fast Program.image st idx _ hidx pc dec) safe
  rwa [cost] at h

theorem tAddr_val (T x : Nat) : tAddr T x = wordAddress (workSlot T) (16 + 8 * x) := rfl

theorem run_zfLoop (T N : Nat) (hT : T < 288) (hN : N ≤ 256) :
    ∀ (cnt i : Nat) (st : State), i + cnt = N → 0 < cnt →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 4481) →
      st.getReg .x12 = tAddr T i → st.getReg .x14 = tAddr T N →
      ∃ fin, Runs Program.image st fin (3 * cnt) (3 * cnt) ∧
        fin.pc = BitVec.ofNat 64 (4096 + 4 * 4484) ∧ fin.getReg .x12 = tAddr T N ∧
        (∀ x, i ≤ x → x < N → fin.getMem (tAddr T x) = 0#64) ∧
        (∀ a, (∀ x, i ≤ x → x < N → a ≠ tAddr T x) → fin.getMem a = st.getMem a) ∧
        (∀ reg, reg ≠ .x12 → fin.getReg reg = st.getReg reg) := by
  intro cnt
  induction cnt with
  | zero => intro i st h h0; omega
  | succ cnt ih =>
    intro i st total _ pc r12 r14
    have addr : st.getReg .x12 + signExtend12 0 = wordAddress (workSlot T) (16 + 8 * i) := by
      rw [r12, ext0, BitVec.add_zero]; rfl
    have run1 := run_sd1 st 4481 .x12 .x0 0 T (16 + 8 * i) (by decide) hT (by omega) (by omega) pc rfl addr
    obtain ⟨p1, g1, m1⟩ := sd_fields st .x12 .x0 0
    set s1 := execInstrBr st (.SD .x12 .x0 0)
    have p1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4482) := by rw [p1, pc, pc_step]
    have run2 := run_alu1 s1 4482 (.ADDI .x12 .x12 8) (by decide) p1' rfl rfl rfl
    obtain ⟨p2, x2, g2, m2⟩ := addi_fields s1 .x12 .x12 8 (by decide)
    set s2 := execInstrBr s1 (.ADDI .x12 .x12 8)
    have p2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4483) := by rw [p2, p1', pc_step]
    have x12' : s2.getReg .x12 = tAddr T (i + 1) := by rw [x2, g1, r12, ext8, tAddr_succ]
    have x14' : s2.getReg .x14 = tAddr T N := by rw [g2 .x14 (by decide), g1, r14]
    have mem2 : ∀ a, s2.getMem a = if a = tAddr T i then 0#64 else st.getMem a := by
      intro a; rw [m2, m1, r12, ext0, BitVec.add_zero, reg_zero]
    have regs2 : ∀ reg, reg ≠ .x12 → s2.getReg reg = st.getReg reg := by
      intro reg h; rw [g2 reg h, g1]
    by_cases last : cnt = 0
    · subst last
      have same : s2.getReg .x12 = s2.getReg .x14 := by rw [x12', x14', show i + 1 = N by omega]
      have run3 := run_bne_fall s2 4483 .x12 .x14 _ p2' (by decide) rfl same
      refine ⟨_, (run1.thenDo run2).thenDo run3, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x12', show i + 1 = N by omega]
      · intro x h1 h2
        have : x = i := by omega
        subst this; rw [mem_pc, mem2, if_pos rfl]
      · intro a h; rw [mem_pc, mem2, if_neg (h i le_rfl (by omega))]
      · intro reg h; rw [reg_pc, regs2 reg h]
    · have diff : s2.getReg .x12 ≠ s2.getReg .x14 := by
        rw [x12', x14']; exact tAddr_ne T _ _ hT (by omega) (by omega) (by omega)
      have run3 := run_bne_taken s2 4483 .x12 .x14 (BitVec.ofInt 13 (-8)) p2' (by decide) rfl diff
      set s3 := s2.setPC (s2.pc + signExtend13 (BitVec.ofInt 13 (-8)))
      have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4481) := by
        show s2.pc + _ = _; rw [p2']; decide
      obtain ⟨fin, run4, pc4, x12f, memz, frame, regs4⟩ :=
        ih (i + 1) s3 (by omega) (by omega) p3 (by rw [reg_pc, x12']) (by rw [reg_pc, x14'])
      refine ⟨fin, by rw [show 3 * (cnt + 1) = 1 + 1 + 1 + 3 * cnt by ring]; exact ((run1.thenDo run2).thenDo run3).thenDo run4, pc4, x12f, ?_, ?_, ?_⟩
      · intro x h1 h2
        by_cases hx : x = i
        · subst hx
          rw [frame _ (fun y hy1 hy2 => tAddr_ne T _ _ hT (by omega) (by omega) (by omega)), mem_pc, mem2, if_pos rfl]
        · exact memz x (by omega) h2
      · intro a h
        rw [frame a (fun y hy1 hy2 => h y (by omega) hy2), mem_pc, mem2, if_neg (h i le_rfl (by omega))]
      · intro reg h; rw [regs4 reg h, reg_pc, regs2 reg h]

end HermiteSVP.RiscvCandidate.Lazy
