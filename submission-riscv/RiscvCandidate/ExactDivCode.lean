import Mathlib.Data.List.GetD
import Mathlib.Data.BitVec
import RiscvCandidate.MainWorkspaceBase
import RiscvCandidate.ProgramNormalize
import RiscvCandidate.ExactDivMath

/-!
Machine-level proof of the exact (Hensel) division routine `exact_div` at
image index 1377. Calling convention as the general division: `x10` points to
the destination slot, `x11` to the numerator, `x12` to the positive divisor,
`x1` holds the return address. Workspace slots 280 and 281 hold the shifted
numerator window and the shifted divisor.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl
theorem mem_set (state : State) (a v b : BitVec 64) :
    (state.setMem a v).getMem b = if b = a then v else state.getMem b := by
  simp [MachineState.setMem, MachineState.getMem]
theorem reg_setMem (state : State) (a v : BitVec 64) (reg : Reg) :
    (state.setMem a v).getReg reg = state.getReg reg := rfl
theorem pc_setMem (state : State) (a v : BitVec 64) :
    (state.setMem a v).pc = state.pc := rfl
theorem pc_setReg (state : State) (r : Reg) (v : BitVec 64) :
    (state.setReg r v).pc = state.pc := by cases r <;> rfl

theorem ext0 : signExtend12 (0 : BitVec 12) = 0#64 := by decide
theorem ext8 : signExtend12 (8 : BitVec 12) = 8#64 := by decide
theorem ext16 : signExtend12 (16 : BitVec 12) = 16#64 := by decide
theorem ext0' : signExtend12 0#12 = 0#64 := by decide
theorem ext8' : signExtend12 8#12 = 8#64 := by decide
theorem ext16' : signExtend12 16#12 = 16#64 := by decide

/-! ### Single branch steps -/

theorem run_bne_taken (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 offset)))
    (different : state.getReg rs1 ≠ state.getReg rs2) :
    Runs Program.image state (state.setPC (state.pc + signExtend13 offset)) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (state.pc + signExtend13 offset)) (by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, different])
  simpa [instructionCycles] using h

theorem run_bne_fall (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BNE rs1 rs2 offset)))
    (same : state.getReg rs1 = state.getReg rs2) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, same, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, pc]
      congr 2
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1)
  simpa [instructionCycles] using h

theorem run_beq_taken (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 offset)))
    (same : state.getReg rs1 = state.getReg rs2) :
    Runs Program.image state (state.setPC (state.pc + signExtend13 offset)) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (state.pc + signExtend13 offset)) (by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, same])
  simpa [instructionCycles] using h

theorem run_beq_fall (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BEQ rs1 rs2 offset)))
    (different : state.getReg rs1 ≠ state.getReg rs2) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, beq_iff_eq, different,
        ↓reduceIte, pc]
      congr 2
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1)
  simpa [instructionCycles] using h

/-! ### Priced straight-line paths -/

theorem Runs.tracePriced {image : Image} (states : Nat → State) (count : Nat) (price : Nat → Nat)
    (trace : ∀ i < count, ∃ instruction,
      fetch image (states i) = some instruction ∧
      ordinaryStep (states i) instruction = some (states (i + 1)) ∧
      instructionCycles instruction = price i) :
    Runs image (states 0) (states count) count (∑ i ∈ Finset.range count, price i) := by
  induction count with
  | zero => simpa using Runs.zero image (states 0)
  | succ count ih =>
    have first := ih (fun i hi => trace i (by omega))
    obtain ⟨instruction, fetched, stepped, cost⟩ := trace count (by omega)
    have last := Runs.ordinary fetched stepped
    rw [cost] at last
    simpa [Finset.sum_range_succ] using first.thenDo last

def pathCycles (instructions : List Instr) : Nat :=
  ∑ i ∈ Finset.range instructions.length, instructionCycles (.base (instructions.getD i .NOP))

theorem run_pathPriced (instructions : List Instr) (positions : List Nat) (state : State)
    (same : positions.length = instructions.length)
    (decoded : ∀ i : Fin instructions.length,
      (Program.image.code[positions[i.val]'(by omega)]?).bind decodeInstruction =
        some (.base instructions[i.val]))
    (pcs : ∀ i : Fin instructions.length,
      ((instructions.take i.val).foldl execInstrBr state).pc =
        BitVec.ofNat 64 (4096 + 4 * positions[i.val]'(by omega)))
    (small : ∀ i : Fin instructions.length, positions[i.val]'(by omega) < 2^40)
    (safe : ∀ i : Fin instructions.length,
      ordinaryStep ((instructions.take i.val).foldl execInstrBr state)
        (.base instructions[i.val]) =
      some (execInstrBr ((instructions.take i.val).foldl execInstrBr state) instructions[i.val])) :
    Runs Program.image state (instructions.foldl execInstrBr state)
      instructions.length (pathCycles instructions) := by
  have next (i : Fin instructions.length) :
      (instructions.take (i.val+1)).foldl execInstrBr state =
        execInstrBr ((instructions.take i.val).foldl execInstrBr state) instructions[i.val] := by
    rw [List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
    rfl
  have result := Runs.tracePriced (fun i => (instructions.take i).foldl execInstrBr state)
    instructions.length (fun i => instructionCycles (.base (instructions.getD i .NOP))) (by
      intro i hi
      let j : Fin instructions.length := ⟨i,hi⟩
      refine ⟨.base instructions[i], ?_, ?_, ?_⟩
      · exact fetch_of_code _ _ _ _ (small j) (pcs j) (decoded j)
      · rw [next j]; exact safe j
      · simp [List.getD_eq_getElem?_getD, hi])
  simpa [pathCycles] using result

/-! ### Memory access validity inside workspace slots -/

theorem load_valid (state : State) (rd rs : Reg) (off : BitVec 12) (index offset : Nat)
    (inside : index < 288) (aligned : offset % 8 = 0) (room : offset + 8 ≤ 4096)
    (address : state.getReg rs + signExtend12 off = wordAddress (workSlot index) offset) :
    ordinaryStep state (.base (.LD rd rs off)) = some (execInstrBr state (.LD rd rs off)) := by
  change (if accessValid (state.getReg rs + signExtend12 off) 8 then some _ else none) = _
  rw [address, wordAddress_access (workSlot_safe index inside) offset aligned room]
  rfl

theorem store_valid (state : State) (rs1 rs2 : Reg) (off : BitVec 12) (index offset : Nat)
    (inside : index < 288) (aligned : offset % 8 = 0) (room : offset + 8 ≤ 4096)
    (address : state.getReg rs1 + signExtend12 off = wordAddress (workSlot index) offset) :
    ordinaryStep state (.base (.SD rs1 rs2 off)) = some (execInstrBr state (.SD rs1 rs2 off)) := by
  change (if accessValid (state.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
  rw [address, wordAddress_access (workSlot_safe index inside) offset aligned room]
  rfl

/-- Memory changes only inside the listed workspace slots. -/
def MemFrame (start finish : State) (written : List Nat) : Prop :=
  ∀ address, (∀ index ∈ written, ∀ offset < 4096, address ≠ wordAddress (workSlot index) offset) →
    finish.getMem address = start.getMem address

theorem MemFrame.refl (state : State) (written : List Nat) : MemFrame state state written :=
  fun _ _ => rfl
theorem MemFrame.trans {a b c : State} {written : List Nat}
    (ab : MemFrame a b written) (bc : MemFrame b c written) : MemFrame a c written :=
  fun address outside => (bc address outside).trans (ab address outside)
theorem MemFrame.of_eq {a b : State} {written : List Nat}
    (same : ∀ address, b.getMem address = a.getMem address) : MemFrame a b written :=
  fun address _ => same address

theorem MemFrame.workEffect {a b : State} {written : List Nat}
    (frame : MemFrame a b written) (main : MainPreserved a b) (small : ∀ w ∈ written, w < 288) :
    WorkEffect a b written := by
  refine ⟨main, ?_⟩
  intro other otherInside outside offset bound
  apply frame
  intro index member offset' bound'
  have different : other ≠ index := by rintro rfl; exact outside member
  exact wordAddress_separate (workSlot_safe other otherInside) (workSlot_safe index (small index member))
    (workSlot_disjoint other index otherInside (small index member) different) offset offset' bound bound'

/-! ### Entry: length test, sign, mask, quotient length -/

def entryLoad (state : State) : State := execInstrBr state (.LD .x13 .x11 8)

def entryInstructions : List Instr :=
  [.LD .x5 .x11 0, .SD .x10 .x5 0, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x3 .x3 32,
   .LD .x14 .x12 8, .SUB .x15 .x13 .x14, .ADDI .x15 .x15 1, .ADDI .x6 .x12 16]
def entryEnd (state : State) : State := entryInstructions.foldl execInstrBr state

def mask32 : BitVec 64 := 0xFFFFFFFF#64

theorem entryLoad_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1377)) :
    (entryLoad state).pc = BitVec.ofNat 64 (4096 + 4 * 1378) ∧
    (entryLoad state).getReg .x13 = state.getMem (state.getReg .x11 + 8#64) ∧
    (∀ address, (entryLoad state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (entryLoad state).getReg reg = state.getReg reg) := by
  simp only [entryLoad, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext8]
  refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun _ => by first | rfl | trivial, ?_⟩
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_entryLoad (state : State) (num : Nat) (hn : num < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1377)) (r11 : state.getReg .x11 = workSlot num) :
    Runs Program.image state (entryLoad state) 1 1 :=
  Runs.ordinary (fetch_of_code _ _ 1377 (.base (.LD .x13 .x11 8)) (by decide) pc rfl)
    (load_valid state .x13 .x11 8 num 8 hn rfl (by decide) (by rw [r11]; rfl))

theorem entryEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1379))
    (apart : state.getReg .x12 + 8#64 ≠ state.getReg .x10) :
    (entryEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1387) ∧
    (entryEnd state).getReg .x3 = mask32 ∧
    (entryEnd state).getReg .x13 = state.getReg .x13 ∧
    (entryEnd state).getReg .x14 = state.getMem (state.getReg .x12 + 8#64) ∧
    (entryEnd state).getReg .x15 = state.getReg .x13 - state.getMem (state.getReg .x12 + 8#64) + 1#64 ∧
    (entryEnd state).getReg .x6 = state.getReg .x12 + 16#64 ∧
    (∀ address, (entryEnd state).getMem address =
      if address = state.getReg .x10 then state.getMem (state.getReg .x11) else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x14 → reg ≠ .x15 →
      (entryEnd state).getReg reg = state.getReg reg) := by
  simp only [entryEnd, entryInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, apart]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (simp [signExtend12]; done) | (simp [signExtend12]; rfl))
  intro reg h3 h5 h6 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_entryEnd (state : State) (dest num den : Nat) (hd : dest < 288) (hn : num < 288) (hv : den < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1379))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (r12 : state.getReg .x12 = workSlot den) :
    Runs Program.image state (entryEnd state) 8 8 := by
  apply run_path entryInstructions [1379,1380,1381,1382,1383,1384,1385,1386] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [entryInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine load_valid _ _ _ _ num 0 hn rfl (by decide) ?_
         simp [entryInstructions, execInstrBr, reg_pc, reg_set, r11, signExtend12, wordAddress]; done)
      | (refine store_valid _ _ _ _ dest 0 hd rfl (by decide) ?_
         simp [entryInstructions, execInstrBr, reg_pc, reg_set, r10, signExtend12, wordAddress]; done)
      | (refine load_valid _ _ _ _ den 8 hv rfl (by decide) ?_
         simp [entryInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, MachineState.setMem,
           MachineState.getReg, MachineState.setReg, MachineState.setPC, signExtend12, wordAddress,
           show state.regs .x12 = workSlot den from r12]
         first | done | rfl)
  · intro i; fin_cases i <;> rfl

/-! ### Zero numerator -/

def zeroInstructions : List Instr := [.SD .x10 .x0 0, .SD .x10 .x0 8, .JALR .x0 .x1 0]
def zeroPath (state : State) : State := zeroInstructions.foldl execInstrBr state

theorem zeroPath_fields (state : State) :
    (zeroPath state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (zeroPath state).getMem address =
      if address = state.getReg .x10 + 8#64 then 0#64 else if address = state.getReg .x10 then 0#64
      else state.getMem address) ∧
    (∀ reg, (zeroPath state).getReg reg = state.getReg reg) := by
  simp only [zeroPath, zeroInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, ext0, ext8, BitVec.add_zero, reg_zero]
  refine ⟨?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg; cases reg <;> simp [reg_zero]

theorem run_zeroPath (state : State) (dest : Nat) (hd : dest < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1496)) (r10 : state.getReg .x10 = workSlot dest) :
    Runs Program.image state (zeroPath state) 3 3 := by
  apply run_path zeroInstructions [1496,1497,1498] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [zeroInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine store_valid _ _ _ _ dest 0 hd rfl (by decide) ?_
         simp [zeroInstructions, execInstrBr, reg_pc, reg_set, r10, signExtend12, wordAddress]; done)
      | (refine store_valid _ _ _ _ dest 8 hd rfl (by decide) ?_
         simp [zeroInstructions, execInstrBr, reg_pc, reg_set, reg_setMem, MachineState.setMem,
           MachineState.getReg, MachineState.setPC, signExtend12, wordAddress,
           show state.regs .x10 = workSlot dest from r10]
         first | done | rfl)
  · intro i; fin_cases i <;> rfl

/-! ### Scan for the lowest nonzero divisor limb -/

def scanLoad (state : State) : State := execInstrBr state (.LD .x7 .x6 0)
def scanAdvanceInstructions : List Instr := [.ADDI .x6 .x6 8, .JAL .x0 (BitVec.ofInt 21 (-12))]
def scanAdvance (state : State) : State := scanAdvanceInstructions.foldl execInstrBr state

theorem wordAddress_add (base : BitVec 64) (a b : Nat) :
    wordAddress base a + BitVec.ofNat 64 b = wordAddress base (a + b) := by
  unfold wordAddress; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem run_scanLoad (state : State) (den j : Nat) (hv : den < 288) (hj : 16 + 8 * j + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1387))
    (r6 : state.getReg .x6 = wordAddress (workSlot den) (16 + 8 * j)) :
    Runs Program.image state (scanLoad state) 1 1 :=
  Runs.ordinary (fetch_of_code _ _ 1387 (.base (.LD .x7 .x6 0)) (by decide) pc rfl)
    (load_valid state .x7 .x6 0 den (16 + 8 * j) hv (by omega) hj (by rw [r6, ext0, BitVec.add_zero]))

theorem scanLoad_fields (state : State) :
    (scanLoad state).pc = state.pc + 4#64 ∧
    (scanLoad state).getReg .x7 = state.getMem (state.getReg .x6) ∧
    (∀ address, (scanLoad state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → (scanLoad state).getReg reg = state.getReg reg) := by
  simp only [scanLoad, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, ext0, BitVec.add_zero]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem scanAdvance_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1389)) :
    (scanAdvance state).pc = BitVec.ofNat 64 (4096 + 4 * 1387) ∧
    (scanAdvance state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (∀ address, (scanAdvance state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → (scanAdvance state).getReg reg = state.getReg reg) := by
  simp only [scanAdvance, scanAdvanceInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (simp [signExtend21]; done) | (simp [signExtend21]; rfl))
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_scanAdvance (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1389)) :
    Runs Program.image state (scanAdvance state) 2 2 := by
  apply run_path scanAdvanceInstructions [1389, 1390] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [scanAdvanceInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-- The scan loop over `m` zero limbs followed by a nonzero limb. -/
theorem run_scan (den : Nat) (hv : den < 288) : ∀ (m j : Nat) (state : State),
    16 + 8 * (j + m) + 8 ≤ 4096 →
    state.pc = BitVec.ofNat 64 (4096 + 4 * 1387) →
    state.getReg .x6 = wordAddress (workSlot den) (16 + 8 * j) →
    (∀ i < m, state.getMem (wordAddress (workSlot den) (16 + 8 * (j + i))) = 0#64) →
    state.getMem (wordAddress (workSlot den) (16 + 8 * (j + m))) ≠ 0#64 →
    ∃ finish, Runs Program.image state finish (4 * m + 2) (4 * m + 2) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1391) ∧
      finish.getReg .x6 = wordAddress (workSlot den) (16 + 8 * (j + m)) ∧
      finish.getReg .x7 = state.getMem (wordAddress (workSlot den) (16 + 8 * (j + m))) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x6 → reg ≠ .x7 → finish.getReg reg = state.getReg reg) := by
  intro m
  induction m with
  | zero =>
    intro j state room pc r6 _ nonzero
    have f1 := scanLoad_fields state
    have run1 := run_scanLoad state den j hv (by omega) pc r6
    have x7 : (scanLoad state).getReg .x7 = state.getMem (wordAddress (workSlot den) (16 + 8 * j)) := by
      rw [f1.2.1, r6]
    have pc1 : (scanLoad state).pc = BitVec.ofNat 64 (4096 + 4 * 1388) := by rw [f1.1, pc]; rfl
    have run2 := run_bne_taken (scanLoad state) 1388 .x7 .x0 12 pc1 (by decide) rfl (by
      rw [x7, reg_zero]; simpa using nonzero)
    refine ⟨_, run1.thenDo run2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pc_set, pc1]; rfl
    · rw [reg_pc, f1.2.2.2 .x6 (by decide), r6]; simp
    · rw [reg_pc, x7]; simp
    · intro address; rw [mem_pc, f1.2.2.1]
    · intro reg h6 h7; rw [reg_pc, f1.2.2.2 reg h7]
  | succ m ih =>
    intro j state room pc r6 zeros nonzero
    have f1 := scanLoad_fields state
    have run1 := run_scanLoad state den j hv (by omega) pc r6
    have x7 : (scanLoad state).getReg .x7 = 0#64 := by
      rw [f1.2.1, r6]; simpa using zeros 0 (by omega)
    have pc1 : (scanLoad state).pc = BitVec.ofNat 64 (4096 + 4 * 1388) := by rw [f1.1, pc]; rfl
    have run2 := run_bne_fall (scanLoad state) 1388 .x7 .x0 12 pc1 (by decide) rfl (by rw [x7, reg_zero])
    set s2 := (scanLoad state).setPC (BitVec.ofNat 64 (4096 + 4 * (1388 + 1)))
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1389) := rfl
    have f3 := scanAdvance_fields s2 pc2
    have run3 := run_scanAdvance s2 pc2
    have r6' : (scanAdvance s2).getReg .x6 = wordAddress (workSlot den) (16 + 8 * (j + 1)) := by
      rw [f3.2.1, reg_pc, f1.2.2.2 .x6 (by decide), r6, wordAddress_add]; congr 1
    have mem3 : ∀ address, (scanAdvance s2).getMem address = state.getMem address := by
      intro address; rw [f3.2.2.1, mem_pc, f1.2.2.1]
    obtain ⟨finish, run4, p4, x6', x7', m4, r4⟩ := ih (j + 1) (scanAdvance s2) (by omega) f3.1 r6'
      (by intro i hi; rw [mem3, show j + 1 + i = j + (i + 1) by omega]; exact zeros (i + 1) (by omega))
      (by rw [mem3, show j + 1 + m = j + (m + 1) by omega]; exact nonzero)
    have run := ((run1.thenDo run2).thenDo run3).thenDo run4
    rw [show 1 + 1 + 2 + (4 * m + 2) = 4 * (m + 1) + 2 by ring] at run
    refine ⟨finish, run, p4, ?_, ?_, ?_, ?_⟩
    · rw [x6', show j + 1 + m = j + (m + 1) by omega]
    · rw [x7', mem3, show j + 1 + m = j + (m + 1) by omega]
    · intro address; rw [m4, mem3]
    · intro reg h6 h7
      rw [r4 reg h6 h7, f3.2.2.2 reg h6, reg_pc, f1.2.2.2 reg h7]

/-! ### Trailing zeros of the lowest nonzero divisor limb -/

def ctzStage (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 % 2 ^ k = 0 then (p.1 / 2 ^ k, p.2 + k) else p
def ctzAll (w : Nat) : Nat × Nat :=
  ctzStage 1 (ctzStage 2 (ctzStage 4 (ctzStage 8 (ctzStage 16 (w, 0)))))

theorem ctzAll_spec (w : Nat) (h0 : 0 < w) (h : w < 2 ^ 32) :
    (ctzAll w).2 < 32 ∧ w = 2 ^ (ctzAll w).2 * (ctzAll w).1 ∧ (ctzAll w).1 % 2 = 1 ∧
      (ctzAll w).1 < 2 ^ 32 := by
  simp only [ctzAll, ctzStage]
  split_ifs <;> simp only [] at * <;> omega

theorem ctzStage_bound (k : Nat) (p : Nat × Nat) (h1 : p.1 < 2 ^ 32) (h2 : p.2 < 32) (hk : k ≤ 16) :
    (ctzStage k p).1 < 2 ^ 32 ∧ (ctzStage k p).2 ≤ p.2 + k := by
  unfold ctzStage
  split
  · exact ⟨lt_of_le_of_lt (Nat.div_le_self _ _) h1, le_refl _⟩
  · exact ⟨h1, by omega⟩

theorem shift_zero_iff (v k : Nat) (hv : v < 2 ^ 64) (hk : k ≤ 64) :
    (BitVec.ofNat 64 v <<< (64 - k)) = 0#64 ↔ v % 2 ^ k = 0 := by
  have split : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftLeft_eq, split,
      mul_comm v, Nat.mul_mod_mul_left, show (0#64).toNat = 0 from rfl] at this
    exact (Nat.mul_eq_zero.mp this).resolve_left (by positivity)
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftLeft_eq, split,
      mul_comm v, Nat.mul_mod_mul_left, h]
    simp

theorem ult_one (x : BitVec 64) : BitVec.ult x (signExtend12 1) = decide (x = 0#64) := by
  have one : signExtend12 (1 : BitVec 12) = 1#64 := by decide
  rw [one]
  by_cases h : x = 0#64
  · subst h; decide
  · simp only [h, decide_false]
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, not_lt]
    have : x.toNat ≠ 0 := by
      intro z; exact h (BitVec.eq_of_toNat_eq (by simpa using z))
    simp; omega

def stageInstructions (a b : BitVec 6) : List Instr :=
  [.SLLI .x9 .x7 a, .SLTIU .x9 .x9 1, .SLLI .x9 .x9 b, .SRL .x7 .x7 .x9, .ADD .x4 .x4 .x9]
def stageEnd (a b : BitVec 6) (state : State) : State := (stageInstructions a b).foldl execInstrBr state

theorem stageEnd_fields (a b : BitVec 6) (state : State) (v t : Nat) (hv : v < 2 ^ 32) (ht : t < 32)
    (ha : a.toNat = 64 - 2 ^ b.toNat) (hb : b.toNat ≤ 4)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 v) (r4 : state.getReg .x4 = BitVec.ofNat 64 t) :
    (stageEnd a b state).pc = state.pc + 20#64 ∧
    (stageEnd a b state).getReg .x7 = BitVec.ofNat 64 (ctzStage (2 ^ b.toNat) (v, t)).1 ∧
    (stageEnd a b state).getReg .x4 = BitVec.ofNat 64 (ctzStage (2 ^ b.toNat) (v, t)).2 ∧
    (∀ address, (stageEnd a b state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x7 → reg ≠ .x9 → (stageEnd a b state).getReg reg = state.getReg reg) := by
  have kle : 2 ^ b.toNat ≤ 16 := by
    calc 2 ^ b.toNat ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hb
      _ = 16 := rfl
  have shiftIff := shift_zero_iff v (2 ^ b.toNat) (by omega) (by omega)
  simp only [stageEnd, stageInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r7, r4, ult_one, ha]
  have one : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  refine ⟨by bv_omega, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  · unfold ctzStage
    by_cases h : v % 2 ^ 2 ^ b.toNat = 0
    · have z := shiftIff.mpr h
      simp only [z, decide_true, ↓reduceIte, h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
      congr 2
      rw [BitVec.toNat_shiftLeft]
      simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, one, one_mul]
      have : 2 ^ b.toNat < 2 ^ 64 := by omega
      omega
    · have z : ¬ (BitVec.ofNat 64 v <<< (64 - 2 ^ b.toNat)) = 0#64 := fun e => h (shiftIff.mp e)
      simp only [z, decide_false, ↓reduceIte, h]
      simp
  · unfold ctzStage
    by_cases h : v % 2 ^ 2 ^ b.toNat = 0
    · have z := shiftIff.mpr h
      simp only [z, decide_true, ↓reduceIte, h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
      simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, one, one_mul]
      have : 2 ^ b.toNat < 2 ^ 64 := by omega
      omega
    · have z : ¬ (BitVec.ofNat 64 v <<< (64 - 2 ^ b.toNat)) = 0#64 := fun e => h (shiftIff.mp e)
      simp only [z, decide_false, ↓reduceIte, h]
      simp
  · intro reg h4 h7 h9; cases reg <;> simp_all [reg_zero]

def lastStageInstructions : List Instr :=
  [.SLLI .x9 .x7 63, .SLTIU .x9 .x9 1, .SRL .x7 .x7 .x9, .ADD .x4 .x4 .x9]
def lastStageEnd (state : State) : State := lastStageInstructions.foldl execInstrBr state

theorem lastStageEnd_fields (state : State) (v t : Nat) (hv : v < 2 ^ 32) (ht : t < 32)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 v) (r4 : state.getReg .x4 = BitVec.ofNat 64 t) :
    (lastStageEnd state).pc = state.pc + 16#64 ∧
    (lastStageEnd state).getReg .x7 = BitVec.ofNat 64 (ctzStage 1 (v, t)).1 ∧
    (lastStageEnd state).getReg .x4 = BitVec.ofNat 64 (ctzStage 1 (v, t)).2 ∧
    (∀ address, (lastStageEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x7 → reg ≠ .x9 → (lastStageEnd state).getReg reg = state.getReg reg) := by
  have shiftIff := shift_zero_iff v 1 (by omega) (by omega)
  simp only [lastStageEnd, lastStageInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r7, r4, ult_one]
  have one : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have sh : (63 : BitVec 6).toNat = 64 - 1 := rfl
  rw [sh]
  refine ⟨by bv_omega, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  · unfold ctzStage
    by_cases h : v % 2 ^ 1 = 0
    · have z := shiftIff.mpr h
      simp only [z, decide_true, ↓reduceIte, h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, one, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    · have z : ¬ (BitVec.ofNat 64 v <<< (64 - 1)) = 0#64 := fun e => h (shiftIff.mp e)
      simp only [z, decide_false, ↓reduceIte, h]
      simp
  · unfold ctzStage
    by_cases h : v % 2 ^ 1 = 0
    · have z := shiftIff.mpr h
      simp only [z, decide_true, ↓reduceIte, h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, one]
      omega
    · have z : ¬ (BitVec.ofNat 64 v <<< (64 - 1)) = 0#64 := fun e => h (shiftIff.mp e)
      simp only [z, decide_false, ↓reduceIte, h]
      simp
  · intro reg h4 h7 h9; cases reg <;> simp_all [reg_zero]

theorem run_stage16 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1392)) :
    Runs Program.image state (stageEnd 48 4 state) 5 5 := by
  apply run_path (stageInstructions 48 4) [1392,1393,1394,1395,1396] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [stageInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_stage8 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1397)) :
    Runs Program.image state (stageEnd 56 3 state) 5 5 := by
  apply run_path (stageInstructions 56 3) [1397,1398,1399,1400,1401] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [stageInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_stage4 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1402)) :
    Runs Program.image state (stageEnd 60 2 state) 5 5 := by
  apply run_path (stageInstructions 60 2) [1402,1403,1404,1405,1406] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [stageInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_stage2 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1407)) :
    Runs Program.image state (stageEnd 62 1 state) 5 5 := by
  apply run_path (stageInstructions 62 1) [1407,1408,1409,1410,1411] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [stageInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_lastStage (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1412)) :
    Runs Program.image state (lastStageEnd state) 4 4 := by
  apply run_path lastStageInstructions [1412,1413,1414,1415] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [lastStageInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def ctzInit (state : State) : State := execInstrBr state (.ADDI .x4 .x0 0)

theorem run_ctzInit (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1391)) :
    Runs Program.image state (ctzInit state) 1 1 :=
  Runs.ordinary (fetch_of_code _ _ 1391 (.base (.ADDI .x4 .x0 0)) (by decide) pc rfl) rfl

theorem ctzInit_fields (state : State) :
    (ctzInit state).pc = state.pc + 4#64 ∧ (ctzInit state).getReg .x4 = BitVec.ofNat 64 0 ∧
    (∀ address, (ctzInit state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → (ctzInit state).getReg reg = state.getReg reg) := by
  simp only [ctzInit, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, reg_zero, ext0]
  refine ⟨rfl, rfl, fun _ => by first | rfl | trivial, ?_⟩
  intro reg h; cases reg <;> simp_all [reg_zero]

/-- The whole trailing-zero count: five stages starting from `x4 = 0`. -/
theorem run_ctz (state : State) (w : Nat) (h0 : 0 < w) (hw : w < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1391)) (r7 : state.getReg .x7 = BitVec.ofNat 64 w) :
    ∃ finish, Runs Program.image state finish 25 25 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1416) ∧
      finish.getReg .x4 = BitVec.ofNat 64 (ctzAll w).2 ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x4 → reg ≠ .x7 → reg ≠ .x9 → finish.getReg reg = state.getReg reg) := by
  have f0 := ctzInit_fields state
  let s0 := ctzInit state
  have p0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 1392) := by rw [f0.1, pc]; rfl
  have v0 : s0.getReg .x7 = BitVec.ofNat 64 w := by rw [f0.2.2.2 .x7 (by decide), r7]
  -- stage 16
  have b1 := ctzStage_bound 16 (w, 0) hw (by simp) (by decide)
  have f1 := stageEnd_fields 48 4 s0 w 0 hw (by decide) rfl (by decide) v0 f0.2.1
  let s1 := stageEnd 48 4 s0
  have p1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1397) := by rw [f1.1, p0]; rfl
  -- stage 8
  have b2 := ctzStage_bound 8 _ b1.1 (by simp at b1 ⊢; omega) (by decide)
  have f2 := stageEnd_fields 56 3 s1 _ _ b1.1 (by simp at b1 ⊢; omega) rfl (by decide) f1.2.1 f1.2.2.1
  let s2 := stageEnd 56 3 s1
  have p2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1402) := by rw [f2.1, p1]; rfl
  -- stage 4
  have b3 := ctzStage_bound 4 _ b2.1 (by simp at b1 b2 ⊢; omega) (by decide)
  have f3 := stageEnd_fields 60 2 s2 _ _ b2.1 (by simp at b1 b2 ⊢; omega) rfl (by decide) f2.2.1 f2.2.2.1
  let s3 := stageEnd 60 2 s2
  have p3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1407) := by rw [f3.1, p2]; rfl
  -- stage 2
  have b4 := ctzStage_bound 2 _ b3.1 (by simp at b1 b2 b3 ⊢; omega) (by decide)
  have f4 := stageEnd_fields 62 1 s3 _ _ b3.1 (by simp at b1 b2 b3 ⊢; omega) rfl (by decide) f3.2.1 f3.2.2.1
  let s4 := stageEnd 62 1 s3
  have p4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 1412) := by rw [f4.1, p3]; rfl
  -- stage 1
  have f5 := lastStageEnd_fields s4 _ _ b4.1 (by simp at b1 b2 b3 b4 ⊢; omega) f4.2.1 f4.2.2.1
  let s5 := lastStageEnd s4
  refine ⟨s5, ((((run_ctzInit state pc).thenDo (run_stage16 s0 p0)).thenDo (run_stage8 s1 p1)).thenDo
    (run_stage4 s2 p2) |>.thenDo (run_stage2 s3 p3)).thenDo (run_lastStage s4 p4), ?_, ?_, ?_, ?_⟩
  · rw [f5.1, p4]; rfl
  · rw [f5.2.2.1]; rfl
  · intro address
    rw [f5.2.2.2.1, f4.2.2.2.1, f3.2.2.2.1, f2.2.2.2.1, f1.2.2.2.1, f0.2.2.1]
  · intro reg h4 h7 h9
    rw [f5.2.2.2.2 reg h4 h7 h9, f4.2.2.2.2 reg h4 h7 h9, f3.2.2.2.2 reg h4 h7 h9, f2.2.2.2.2 reg h4 h7 h9,
      f1.2.2.2.2 reg h4 h7 h9, f0.2.2.2 reg h4]

/-! ### Pointer setup and the first extraction call -/

def pointerInstructions : List Instr :=
  [.SUB .x8 .x6 .x12, .SLLI .x14 .x14 3, .ADD .x14 .x14 .x12, .ADDI .x14 .x14 16,
   .SLLI .x13 .x13 3, .ADD .x13 .x13 .x11, .ADDI .x13 .x13 16, .JAL .x0 7604,
   .LD .x5 .x14 (BitVec.ofInt 12 (-8)), .LD .x7 .x13 (BitVec.ofInt 12 (-8)), .SLTU .x7 .x7 .x5,
   .SUB .x15 .x15 .x7, .SLLI .x15 .x15 3, .JAL .x0 (BitVec.ofInt 21 (-7620)),
   .ADD .x12 .x12 .x8, .ADD .x6 .x11 .x8, .ADDI .x7 .x13 0, .ADDI .x9 .x10 8, .ADDI .x9 .x9 8,
   .ADD .x11 .x9 .x15, .JAL .x5 3656]
def pointerEnd (state : State) : State := pointerInstructions.foldl execInstrBr state

theorem shl3 (x : BitVec 64) : x <<< (3 : BitVec 6).toNat = x * 8#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem lui536 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (536 : BitVec 20) <<< 12) = 0x218000#64 := by
  decide
theorem lui537 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (537 : BitVec 20) <<< 12) = 0x219000#64 := by
  decide
theorem lui1 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (1 : BitVec 20) <<< 12) = 4096#64 := by
  decide

theorem slot280 : workSlot 280 = 0x218000#64 := by decide
theorem slot281 : workSlot 281 = 0x219000#64 := by decide

theorem extTopM8 : signExtend12 (BitVec.ofInt 12 (-8)) = 0#64 - 8#64 := by decide

/-- The top limb of a stored list of `L ≥ 1` limbs, one word below its end pointer. -/
theorem top_address (index L : Nat) (hi : index < 288) (hL1 : 1 ≤ L) (hL : L ≤ 256) :
    BitVec.ofNat 64 L * 8#64 + workSlot index + 16#64 + (0#64 - 8#64) =
      wordAddress (workSlot index) (16 + 8 * (L - 1)) := by
  unfold wordAddress workSlot indexedSlot Program.basisBase
  bv_omega

theorem pointerEnd_fields (state : State) (dest num den N D a nT dT : Nat)
    (hd : dest < 288) (hn : num < 288) (hv : den < 288) (hN : N ≤ 256) (hD1 : 1 ≤ D) (hD : D ≤ N)
    (hnT : nT < 2 ^ 32) (hdT : dT < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1416))
    (r10 : state.getReg .x10 = workSlot dest)
    (r6 : state.getReg .x6 = wordAddress (workSlot den) (16 + 8 * a))
    (r11 : state.getReg .x11 = workSlot num) (r12 : state.getReg .x12 = workSlot den)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 N) (r14 : state.getReg .x14 = BitVec.ofNat 64 D)
    (r15 : state.getReg .x15 = BitVec.ofNat 64 N - BitVec.ofNat 64 D + 1#64)
    (ntop : state.getMem (wordAddress (workSlot num) (16 + 8 * (N - 1))) = BitVec.ofNat 64 nT)
    (dtop : state.getMem (wordAddress (workSlot den) (16 + 8 * (D - 1))) = BitVec.ofNat 64 dT) :
    (pointerEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2344) ∧
    (pointerEnd state).getReg .x5 = BitVec.ofNat 64 (4096 + 4 * 1431) ∧
    (pointerEnd state).getReg .x6 = wordAddress (workSlot num) (16 + 8 * a) ∧
    (pointerEnd state).getReg .x7 = wordAddress (workSlot num) (16 + 8 * N) ∧
    (pointerEnd state).getReg .x9 = wordAddress (workSlot dest) 16 ∧
    (pointerEnd state).getReg .x11 =
      wordAddress (workSlot dest) (16 + 8 * (N - D + 1 - (if nT < dT then 1 else 0))) ∧
    (pointerEnd state).getReg .x12 = wordAddress (workSlot den) (16 + 8 * a) ∧
    (pointerEnd state).getReg .x14 = wordAddress (workSlot den) (16 + 8 * D) ∧
    (∀ address, (pointerEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (pointerEnd state).getReg reg = state.getReg reg) := by
  have ult : (BitVec.ofNat 64 nT).ult (BitVec.ofNat 64 dT) = decide (nT < dT) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [pointerEnd, pointerInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r6, r10, r11, r12, r13, r14, r15,
    ext0, ext8, ext16, extTopM8, shl3, top_address den D hv hD1 (by omega), top_address num N hn (by omega) hN,
    ntop, dtop, ult]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  all_goals try (simp [signExtend21]; done)
  all_goals try (first | rfl | (simp [signExtend21]; rfl))
  all_goals try (unfold wordAddress workSlot indexedSlot Program.basisBase; bv_omega)
  · unfold wordAddress workSlot indexedSlot Program.basisBase
    by_cases lt : nT < dT
    · simp only [lt, decide_true, if_true]
      have : N - D + 1 - 1 = N - D := by omega
      rw [this]
      bv_omega
    · simp only [lt, decide_false, if_false, Bool.false_eq_true, Nat.sub_zero]
      bv_omega
  · intro reg h5 h6 h7 h8 h9 h11 h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_pointer (state : State) (num den N D : Nat) (hn : num < 288) (hv : den < 288)
    (hN : N ≤ 256) (hD1 : 1 ≤ D) (hD : D ≤ N)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1416))
    (r11 : state.getReg .x11 = workSlot num) (r12 : state.getReg .x12 = workSlot den)
    (r13 : state.getReg .x13 = BitVec.ofNat 64 N) (r14 : state.getReg .x14 = BitVec.ofNat 64 D) :
    Runs Program.image state (pointerEnd state) 21 21 := by
  apply run_path pointerInstructions
    [1416,1417,1418,1419,1420,1421,1422,1423,3324,3325,3326,3327,3328,3329,1424,1425,1426,1427,1428,1429,1430]
    state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [pointerInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc, signExtend21] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · refine load_valid _ _ _ _ den (16 + 8 * (D - 1)) hv (by omega) (by omega) ?_
      simp only [pointerInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, pc_set,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, r12, r13, r14, shl3, ext16, extTopM8]
      exact top_address den D hv hD1 (by omega)
    · refine load_valid _ _ _ _ num (16 + 8 * (N - 1)) hn (by omega) (by omega) ?_
      simp only [pointerInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, pc_set,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, r11, r12, r13, r14, shl3, ext16,
        extTopM8, MachineState.getMem_setReg]
      exact top_address num N hn (by omega) hN
    all_goals rfl
  · intro i; fin_cases i <;> rfl

/-! ### The extraction subroutine -/

theorem mask_select (x : BitVec 64) (c : Bool) :
    (x &&& (0#64 - if c then (1 : BitVec 64) else 0)) = if c then x else 0#64 := by
  cases c
  · simp
  · have h : (0#64 - if true = true then (1 : BitVec 64) else 0) = BitVec.allOnes 64 := by decide
    rw [h, BitVec.and_allOnes]; rfl

theorem and_mask32 (x : BitVec 64) : x &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (0xFFFFFFFF : Nat) % 2 ^ 64 = 2 ^ 32 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (a := x.toNat % 2^32) (by omega)]

theorem extract_value (lo hi t : Nat) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) (ht : t < 32) :
    ((BitVec.ofNat 64 lo + (BitVec.ofNat 64 hi <<< (32 : BitVec 6).toNat)) >>>
        ((BitVec.ofNat 64 t).toNat % 64)) &&& 0xFFFFFFFF#64 =
      BitVec.ofNat 64 ((lo + hi * 2 ^ 32) / 2 ^ t % 2 ^ 32) := by
  rw [and_mask32]
  congr 1
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h32 : (32 : BitVec 6).toNat = 32 := rfl
  rw [h32, Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := t) (by omega),
    Nat.mod_eq_of_lt (a := lo) (by omega), Nat.mod_eq_of_lt (a := hi) (by omega),
    Nat.mod_eq_of_lt (a := hi * 2 ^ 32) (by omega), Nat.mod_eq_of_lt (a := lo + hi * 2 ^ 32) (by omega)]

def extractBodyInstructions : List Instr :=
  [.LD .x8 .x6 0, .SLTU .x13 .x6 .x7, .SUB .x13 .x0 .x13, .AND .x8 .x8 .x13,
   .ADDI .x15 .x6 8, .LD .x13 .x6 8, .SLTU .x15 .x15 .x7, .SUB .x15 .x0 .x15, .AND .x13 .x13 .x15,
   .SLLI .x13 .x13 32, .ADD .x8 .x8 .x13, .SRL .x8 .x8 .x4, .AND .x8 .x8 .x3, .SD .x9 .x8 0,
   .ADDI .x6 .x6 8, .ADDI .x9 .x9 8]
def extractBody (state : State) : State := extractBodyInstructions.foldl execInstrBr state

def extractWord (state : State) : BitVec 64 :=
  (((state.getMem (state.getReg .x6) &&&
        (0#64 - if BitVec.ult (state.getReg .x6) (state.getReg .x7) then (1 : BitVec 64) else 0)) +
      ((state.getMem (state.getReg .x6 + 8#64) &&&
        (0#64 - if BitVec.ult (state.getReg .x6 + 8#64) (state.getReg .x7) then (1 : BitVec 64) else 0))
        <<< (32 : BitVec 6).toNat)) >>> ((state.getReg .x4).toNat % 64)) &&& state.getReg .x3

theorem extractBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1499)) :
    (extractBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1515) ∧
    (extractBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (extractBody state).getReg .x9 = state.getReg .x9 + 8#64 ∧
    (∀ address, (extractBody state).getMem address =
      if address = state.getReg .x9 then extractWord state else state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      (extractBody state).getReg reg = state.getReg reg) := by
  simp only [extractBody, extractBodyInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h6 h8 h9 h13 h15; cases reg <;> simp_all [reg_zero]

theorem run_extractBody (state : State) (S T i j : Nat) (hS : S < 288) (hT : T < 288)
    (hi : 16 + 8 * i + 16 ≤ 4096) (hj : 16 + 8 * j + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1499))
    (r6 : state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * i))
    (r9 : state.getReg .x9 = wordAddress (workSlot T) (16 + 8 * j)) :
    Runs Program.image state (extractBody state) 16 16 := by
  apply run_path extractBodyInstructions
    [1499,1500,1501,1502,1503,1504,1505,1506,1507,1508,1509,1510,1511,1512,1513,1514] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [extractBodyInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · refine load_valid _ _ _ _ S (16 + 8 * i) hS (by omega) (by omega) ?_
      simp [extractBodyInstructions, r6, ext0']
    all_goals try rfl
    · refine load_valid _ _ _ _ S (16 + 8 * i + 8) hS (by omega) (by omega) ?_
      simp [extractBodyInstructions, execInstrBr, reg_pc, reg_set, r6, ext8', wordAddress_add]
    · refine store_valid _ _ _ _ T (16 + 8 * j) hT (by omega) (by omega) ?_
      simp [extractBodyInstructions, execInstrBr, reg_pc, reg_set, r9, ext0']
  · intro i; fin_cases i <;> rfl

/-- Digits of an array with length `L`, zero beyond. -/
def fz (f : ℕ → ℕ) (L k : ℕ) : ℕ := if k < L then f k else 0

/-- Digit `j` of the value shifted right by `32·a + t` bits. -/
def shiftedDigit (f : ℕ → ℕ) (L a t j : ℕ) : ℕ :=
  (fz f L (a + j) + fz f L (a + j + 1) * 2 ^ 32) / 2 ^ t % 2 ^ 32

theorem wordAddress_ult (index p q : Nat) (inside : index < 288) (hp : p ≤ 4096) (hq : q ≤ 4096) :
    BitVec.ult (wordAddress (workSlot index) p) (wordAddress (workSlot index) q) = decide (p < q) := by
  have safe := workSlot_safe index inside
  simp only [BitVec.ult, wordAddress_toNat safe p hp, wordAddress_toNat safe q hq]
  simp

theorem wordAddress_ne (index p q : Nat) (inside : index < 288) (hp : p ≤ 4096) (hq : q ≤ 4096)
    (different : p ≠ q) : wordAddress (workSlot index) p ≠ wordAddress (workSlot index) q := by
  intro h
  exact different ((wordAddress_injective (workSlot_safe index inside) p q hp hq).mp h)

theorem slots_ne (first second p q : Nat) (hf : first < 288) (hs : second < 288) (hp : p < 4096) (hq : q < 4096)
    (different : first ≠ second) :
    wordAddress (workSlot first) p ≠ wordAddress (workSlot second) q :=
  wordAddress_separate (workSlot_safe first hf) (workSlot_safe second hs)
    (workSlot_disjoint first second hf hs different) p q hp hq

theorem extractWord_value (state : State) (S L a t j : Nat) (f : ℕ → ℕ) (hS : S < 288)
    (hL : 16 + 8 * L ≤ 4096) (room : 16 + 8 * (a + j + 1) + 8 ≤ 4096) (ht : t < 32)
    (digits : ∀ k < L, f k < 2 ^ 32)
    (memory : ∀ k < L, state.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k))
    (r3 : state.getReg .x3 = mask32) (r4 : state.getReg .x4 = BitVec.ofNat 64 t)
    (r6 : state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + j)))
    (r7 : state.getReg .x7 = wordAddress (workSlot S) (16 + 8 * L)) :
    extractWord state = BitVec.ofNat 64 (shiftedDigit f L a t j) := by
  unfold extractWord shiftedDigit
  rw [r6, r7, r4, r3, wordAddress_add, wordAddress_ult S _ _ hS (by omega) hL,
    wordAddress_ult S _ _ hS (by omega) hL, mask_select, mask_select]
  have lo : (if decide (16 + 8 * (a + j) < 16 + 8 * L) = true then
      state.getMem (wordAddress (workSlot S) (16 + 8 * (a + j))) else 0#64) =
      BitVec.ofNat 64 (fz f L (a + j)) := by
    unfold fz
    by_cases h : a + j < L
    · rw [if_pos (by simp; omega), if_pos h, memory _ h]; done
    · rw [if_neg (by simp; omega), if_neg h]
  have hi : (if decide (16 + 8 * (a + j) + 8 < 16 + 8 * L) = true then
      state.getMem (wordAddress (workSlot S) (16 + 8 * (a + j) + 8)) else 0#64) =
      BitVec.ofNat 64 (fz f L (a + j + 1)) := by
    unfold fz
    by_cases h : a + j + 1 < L
    · rw [if_pos (by simp; omega), if_pos h, ← memory _ h]; congr 2
    · rw [if_neg (by simp; omega), if_neg h]
  have flo : fz f L (a + j) < 2 ^ 32 := by
    unfold fz; split <;> first | exact digits _ (by assumption) | norm_num
  have fhi : fz f L (a + j + 1) < 2 ^ 32 := by
    unfold fz; split <;> first | exact digits _ (by assumption) | norm_num
  rw [lo, hi]
  exact extract_value _ _ t flo fhi ht

def extractReturn (state : State) : State := execInstrBr state (.JALR .x0 .x5 0)

/-- The extraction loop writes `count` shifted digits and returns through `x5`. -/
theorem run_extract (S T L a t Q : Nat) (f : ℕ → ℕ) (hS : S < 288) (hT : T < 288) (apart : S ≠ T)
    (hL : 16 + 8 * L ≤ 4096) (room : 16 + 8 * (a + Q) + 16 ≤ 4096) (hQ : 16 + 8 * Q ≤ 4096) (ht : t < 32)
    (digits : ∀ k < L, f k < 2 ^ 32) :
    ∀ (count j : Nat) (state : State), j + count = Q → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1499) →
      (∀ k < L, state.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k)) →
      state.getReg .x3 = mask32 → state.getReg .x4 = BitVec.ofNat 64 t →
      state.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + j)) →
      state.getReg .x7 = wordAddress (workSlot S) (16 + 8 * L) →
      state.getReg .x9 = wordAddress (workSlot T) (16 + 8 * j) →
      state.getReg .x11 = wordAddress (workSlot T) (16 + 8 * Q) →
      ∃ finish, Runs Program.image state finish (17 * count + 1) (17 * count + 1) ∧
        finish.pc = state.getReg .x5 &&& ~~~(1#64) ∧
        (∀ i, j ≤ i → i < Q →
          finish.getMem (wordAddress (workSlot T) (16 + 8 * i)) = BitVec.ofNat 64 (shiftedDigit f L a t i)) ∧
        (∀ address, (∀ i, j ≤ i → i < Q → address ≠ wordAddress (workSlot T) (16 + 8 * i)) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state _ h; omega
  | succ count ih =>
    intro j state total _ pc memory r3 r4 r6 r7 r9 r11
    have f1 := extractBody_fields state pc
    have run1 := run_extractBody state S T (a + j) j hS hT (by omega) (by omega) pc r6 r9
    let s1 := extractBody state
    have value := extractWord_value state S L a t j f hS hL (by omega) ht digits memory r3 r4 r6 r7
    have mem1 : ∀ address, s1.getMem address =
        if address = wordAddress (workSlot T) (16 + 8 * j) then BitVec.ofNat 64 (shiftedDigit f L a t j)
        else state.getMem address := by
      intro address; rw [f1.2.2.2.1, r9, value]
    have x9 : s1.getReg .x9 = wordAddress (workSlot T) (16 + 8 * (j + 1)) := by
      rw [f1.2.2.1, r9, wordAddress_add]; congr 1
    have x6 : s1.getReg .x6 = wordAddress (workSlot S) (16 + 8 * (a + (j + 1))) := by
      rw [f1.2.1, r6, wordAddress_add]; congr 1
    have x11 : s1.getReg .x11 = wordAddress (workSlot T) (16 + 8 * Q) := by
      rw [f1.2.2.2.2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), r11]
    have pc1 := f1.1
    have regs1 := f1.2.2.2.2
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x9 = s1.getReg .x11 := by rw [x9, x11]; congr 2; omega
      have run2 := run_bne_fall s1 1515 .x9 .x11 _ pc1 (by decide) rfl same
      let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (1515 + 1)))
      have run3 : Runs Program.image s2 (extractReturn s2) 1 1 :=
        Runs.ordinary (fetch_of_code _ _ 1516 (.base (.JALR .x0 .x5 0)) (by decide) rfl rfl) rfl
      refine ⟨extractReturn s2, (run1.thenDo run2).thenDo run3, ?_, ?_, ?_, ?_⟩
      · simp only [extractReturn, execInstrBr, pc_set]
        rw [show s2.getReg .x5 = state.getReg .x5 from
          (reg_pc _ _ _).trans (regs1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)), ext0,
          BitVec.add_zero]
      · intro i hi hiQ
        have : i = j := by omega
        subst this
        simp only [extractReturn, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        rw [mem_pc, mem1, if_pos rfl]
      · intro address outside
        simp only [extractReturn, execInstrBr, MachineState.getMem_setPC, MachineState.getMem_setReg]
        rw [mem_pc, mem1, if_neg (outside j (le_refl _) (by omega))]
      · intro reg h6 h8 h9 h13 h15
        simp only [extractReturn, execInstrBr, reg_pc, reg_set]
        split
        · subst_vars; rfl
        · exact (reg_pc _ _ _).trans (regs1 reg h6 h8 h9 h13 h15)
    · have different : s1.getReg .x9 ≠ s1.getReg .x11 := by
        rw [x9, x11]; exact wordAddress_ne T _ _ hT (by omega) hQ (by omega)
      have run2 := run_bne_taken s1 1515 .x9 .x11 _ pc1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-64)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1499) := by
        show (extractBody state).pc + signExtend13 (BitVec.ofInt 13 (-64)) = _
        rw [pc1]; decide
      have mem2 : ∀ k < L, s2.getMem (wordAddress (workSlot S) (16 + 8 * k)) = BitVec.ofNat 64 (f k) := by
        intro k hk
        rw [mem_pc, mem1, if_neg (slots_ne S T _ _ hS hT (by omega) (by omega) apart), memory k hk]
      obtain ⟨finish, run3, p3, written3, frame3, regs3⟩ := ih (j + 1) s2 (by omega) (by omega) pc2 mem2
        (by rw [reg_pc, regs1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [reg_pc, regs1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), r4])
        (by rw [reg_pc, x6]) (by rw [reg_pc, regs1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide), r7])
        (by rw [reg_pc, x9]) (by rw [reg_pc, x11])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 16 + 1 + (17 * count + 1) = 17 * (count + 1) + 1 by ring] at run
      refine ⟨finish, run, ?_, ?_, ?_, ?_⟩
      · rw [p3, reg_pc, regs1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide)]
      · intro i hi hiQ
        by_cases hij : i = j
        · subst hij
          rw [frame3 _ (fun i' hi' hiQ' => wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)),
            mem_pc, mem1, if_pos rfl]
        · exact written3 i (by omega) hiQ
      · intro address outside
        rw [frame3 address (fun i hi hiQ => outside i (by omega) hiQ), mem_pc, mem1,
          if_neg (outside j (le_refl _) (by omega))]
      · intro reg h6 h8 h9 h13 h15
        rw [regs3 reg h6 h8 h9 h13 h15, reg_pc, regs1 reg h6 h8 h9 h13 h15]

/-! ### Second extraction call, Newton inverse, Hensel setup -/

def newtonStep (d x : BitVec 64) : BitVec 64 := x * (0 - d * x + 2)
def newton (d : BitVec 64) : BitVec 64 := newtonStep d (newtonStep d (newtonStep d (newtonStep d d)))

theorem newtonStep_identity (d x : BitVec 64) : 1 - d * newtonStep d x = (1 - d * x) ^ 2 := by
  unfold newtonStep
  ring

theorem newton_identity (d : BitVec 64) : d * newton d = 1 - (1 - d * d) ^ 16 := by
  have h : 1 - d * newton d = (1 - d * d) ^ 16 := by
    unfold newton
    rw [newtonStep_identity, newtonStep_identity, newtonStep_identity, newtonStep_identity, ← pow_mul,
      ← pow_mul, ← pow_mul]
  rw [← h]; ring

theorem odd_square_mod (d : Nat) (odd : d % 2 = 1) : d * d % 8 = 1 := by
  rw [Nat.mul_mod]
  have : d % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : d % 8 % 2 = 1 := by omega
  interval_cases h : d % 8 <;> simp_all

theorem newton_inverse (d : Nat) (hd : d < 2 ^ 32) (odd : d % 2 = 1) :
    d * (newton (BitVec.ofNat 64 d)).toNat % 2 ^ 32 = 1 := by
  set D := BitVec.ofNat 64 d
  have one : (1 : BitVec 64).toNat = 1 := rfl
  have key : (D * newton D).toNat % 2 ^ 32 = 1 := by
    rw [newton_identity]
    set y := 1 - D * D
    have y8 : y.toNat % 8 = 0 := by
      have sq := odd_square_mod d odd
      simp only [y, D, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, one]
      rw [Nat.mod_eq_of_lt (a := d) (by omega)]
      have : d * d < 2 ^ 64 := by nlinarith
      rw [Nat.mod_eq_of_lt (a := d * d) this]
      omega
    have yz : y = 8#64 * (y >>> 3) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_ofNat]
      have := y.isLt
      omega
    have u0 : ((y ^ 16).toNat) % 2 ^ 32 = 0 := by
      rw [yz, mul_pow]
      rw [show (8#64) ^ 16 = BitVec.ofNat 64 (2 ^ 48) by decide]
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 64)]
      apply Nat.mod_eq_zero_of_dvd
      apply Dvd.dvd.mul_right
      norm_num
    have ult := (y ^ 16).isLt
    rw [BitVec.toNat_sub, one]
    omega
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 64)] at key
  exact key

def betweenInstructions : List Instr :=
  [.ADDI .x6 .x12 0, .ADDI .x7 .x14 0, .LUI .x9 537, .ADDI .x9 .x9 16, .LUI .x13 1, .ADD .x11 .x11 .x13,
   .JAL .x5 248]
def betweenEnd (state : State) : State := betweenInstructions.foldl execInstrBr state

theorem slot281_add : workSlot 281 = workSlot 280 + 4096#64 := by decide

theorem betweenEnd_fields (state : State) (Q : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1431))
    (r11 : state.getReg .x11 = wordAddress (workSlot 280) (16 + 8 * Q)) :
    (betweenEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1499) ∧
    (betweenEnd state).getReg .x5 = BitVec.ofNat 64 (4096 + 4 * 1438) ∧
    (betweenEnd state).getReg .x6 = state.getReg .x12 ∧
    (betweenEnd state).getReg .x7 = state.getReg .x14 ∧
    (betweenEnd state).getReg .x9 = wordAddress (workSlot 281) 16 ∧
    (betweenEnd state).getReg .x11 = wordAddress (workSlot 281) (16 + 8 * Q) ∧
    (∀ address, (betweenEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 →
      (betweenEnd state).getReg reg = state.getReg reg) := by
  simp only [betweenEnd, betweenInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r11,
    ext0, ext16, slot281, slot280, wordAddress, lui537, lui1, BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  all_goals try (simp [signExtend21]; done)
  all_goals try (first | rfl | (simp [signExtend21]; rfl))
  all_goals try bv_omega
  intro reg h5 h6 h7 h9 h11 h13; cases reg <;> simp_all [reg_zero]

def inverseInstructions : List Instr :=
  [.LUI .x9 537, .LD .x6 .x9 16, .ADDI .x7 .x6 0,
   .MUL .x8 .x6 .x7, .SUB .x8 .x0 .x8, .ADDI .x8 .x8 2, .MUL .x7 .x7 .x8,
   .MUL .x8 .x6 .x7, .SUB .x8 .x0 .x8, .ADDI .x8 .x8 2, .MUL .x7 .x7 .x8,
   .MUL .x8 .x6 .x7, .SUB .x8 .x0 .x8, .ADDI .x8 .x8 2, .MUL .x7 .x7 .x8,
   .MUL .x8 .x6 .x7, .SUB .x8 .x0 .x8, .ADDI .x8 .x8 2, .MUL .x7 .x7 .x8]
def inverseEnd (state : State) : State := inverseInstructions.foldl execInstrBr state

theorem ext2 : signExtend12 (2 : BitVec 12) = 2 := by decide

theorem inverseEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1438)) :
    (inverseEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1457) ∧
    (inverseEnd state).getReg .x7 = newton (state.getMem (wordAddress (workSlot 281) 16)) ∧
    (∀ address, (inverseEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      (inverseEnd state).getReg reg = state.getReg reg) := by
  simp only [inverseEnd, inverseInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc,
    ext0, ext16, ext2, slot281, wordAddress, lui537, BitVec.add_zero, reg_zero]
  refine ⟨?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  · rfl
  · simp only [newton, newtonStep]; rfl
  · intro reg h6 h7 h8 h9; cases reg <;> simp_all [reg_zero]

theorem run_inverse (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1438)) :
    Runs Program.image state (inverseEnd state) 19 43 := by
  have h := run_pathPriced inverseInstructions
    [1438,1439,1440,1441,1442,1443,1444,1445,1446,1447,1448,1449,1450,1451,1452,1453,1454,1455,1456] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [inverseInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      all_goals try rfl
      refine load_valid _ _ _ _ 281 16 (by decide) (by decide) (by decide) ?_
      simp [inverseInstructions, execInstrBr, reg_pc, reg_set, ext16, lui537, slot281, wordAddress]
      decide)
  exact h

def setupInstructions : List Instr :=
  [.LUI .x13 1, .SUB .x11 .x11 .x13, .LUI .x12 536, .ADDI .x12 .x12 16, .ADDI .x14 .x10 16]
def setupEnd (state : State) : State := setupInstructions.foldl execInstrBr state

theorem setupEnd_fields (state : State) (Q : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1457))
    (r11 : state.getReg .x11 = wordAddress (workSlot 281) (16 + 8 * Q)) :
    (setupEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1462) ∧
    (setupEnd state).getReg .x11 = wordAddress (workSlot 280) (16 + 8 * Q) ∧
    (setupEnd state).getReg .x12 = wordAddress (workSlot 280) 16 ∧
    (setupEnd state).getReg .x14 = state.getReg .x10 + 16#64 ∧
    (∀ address, (setupEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (setupEnd state).getReg reg = state.getReg reg) := by
  simp only [setupEnd, setupInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r11,
    ext0, ext16, slot281, slot280, wordAddress, lui536, lui1, BitVec.add_zero]
  refine ⟨?_, ?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try bv_omega
  intro reg h11 h12 h13 h14; cases reg <;> simp_all [reg_zero]

/-! ### The inner Hensel loop -/

open ExactDivMath in
theorem inner_values (q d c r : Nat) (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) (hc : c < 2 ^ 32) (hr : r < 2 ^ 32) :
    let p := BitVec.ofNat 64 q * BitVec.ofNat 64 d + BitVec.ofNat 64 c
    let lo := p &&& 0xFFFFFFFF#64
    (BitVec.ofNat 64 r - lo) &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 (stepDigit r ((q * d + c) % B)) ∧
    p >>> (32 : BitVec 6).toNat + (if BitVec.ult (BitVec.ofNat 64 r) lo then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (stepCarry r (q * d + c)) := by
  intro p lo
  have hqd : q * d ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have small : q * d + c < 2 ^ 64 := by omega
  have hp : p = BitVec.ofNat 64 (q * d + c) := by
    simp only [p, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hlo : lo = BitVec.ofNat 64 ((q * d + c) % 2 ^ 32) := by
    simp only [lo, hp, and_mask32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have lob : (q * d + c) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  constructor
  · rw [hlo, and_mask32]
    congr 1
    unfold stepDigit
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, B_eq]
    rw [Nat.mod_eq_of_lt (a := r) (by omega), Nat.mod_eq_of_lt (a := (q * d + c) % 2 ^ 32) (by omega)]
    generalize (q * d + c) % 4294967296 = x at *
    omega
  · rw [hlo, hp]
    unfold stepCarry
    have ult : BitVec.ult (BitVec.ofNat 64 r) (BitVec.ofNat 64 ((q * d + c) % 2 ^ 32)) =
        decide (r < (q * d + c) % B) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, B_eq]
      rw [Nat.mod_eq_of_lt (a := r) (by omega), Nat.mod_eq_of_lt (by omega)]
      rfl
    rw [ult]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow]
    have h32 : (32 : BitVec 6).toNat = 32 := rfl
    rw [h32, B_eq]
    have hdiv : (q * d + c) / 2 ^ 32 < 2 ^ 32 := by omega
    by_cases h : r < (q * d + c) % 4294967296
    · simp only [h, decide_true, ↓reduceIte]
      have one : (1 : BitVec 64).toNat = 1 := rfl
      first | done | (rw [one]; omega) | omega
    · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]
      have zero : (0 : BitVec 64).toNat = 0 := rfl
      first | done | (rw [zero]; omega) | omega

def innerBodyInstructions : List Instr :=
  [.LD .x13 .x8 0, .MUL .x13 .x5 .x13, .ADD .x13 .x13 .x4, .AND .x15 .x13 .x3, .SRLI .x4 .x13 32,
   .LD .x13 .x6 0, .SLTU .x9 .x13 .x15, .ADD .x4 .x4 .x9, .SUB .x13 .x13 .x15, .AND .x13 .x13 .x3,
   .SD .x6 .x13 0, .ADDI .x6 .x6 8, .ADDI .x8 .x8 8]
def innerBody (state : State) : State := innerBodyInstructions.foldl execInstrBr state

def innerLow (state : State) : BitVec 64 :=
  (state.getReg .x5 * state.getMem (state.getReg .x8) + state.getReg .x4) &&& state.getReg .x3

theorem innerBody_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1471)) :
    (innerBody state).pc = BitVec.ofNat 64 (4096 + 4 * 1484) ∧
    (innerBody state).getReg .x4 =
      (state.getReg .x5 * state.getMem (state.getReg .x8) + state.getReg .x4) >>> (32 : BitVec 6).toNat +
        (if BitVec.ult (state.getMem (state.getReg .x6)) (innerLow state) then (1 : BitVec 64) else 0) ∧
    (innerBody state).getReg .x6 = state.getReg .x6 + 8#64 ∧
    (innerBody state).getReg .x8 = state.getReg .x8 + 8#64 ∧
    (∀ address, (innerBody state).getMem address =
      if address = state.getReg .x6 then (state.getMem (state.getReg .x6) - innerLow state) &&& state.getReg .x3
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      (innerBody state).getReg reg = state.getReg reg) := by
  simp only [innerBody, innerBodyInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, innerLow]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h6 h8 h9 h13 h15; cases reg <;> simp_all [reg_zero]

theorem run_innerBody (state : State) (i j : Nat) (hi : 16 + 8 * i + 8 ≤ 4096) (hj : 16 + 8 * j + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1471))
    (r6 : state.getReg .x6 = wordAddress (workSlot 280) (16 + 8 * i))
    (r8 : state.getReg .x8 = wordAddress (workSlot 281) (16 + 8 * j)) :
    Runs Program.image state (innerBody state) 13 16 := by
  have h := run_pathPriced innerBodyInstructions
    [1471,1472,1473,1474,1475,1476,1477,1478,1479,1480,1481,1482,1483] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [innerBodyInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ 281 (16 + 8 * j) (by decide) (by omega) hj ?_
        simp [innerBodyInstructions, r8, ext0']
      all_goals try rfl
      · refine load_valid _ _ _ _ 280 (16 + 8 * i) (by decide) (by omega) hi ?_
        simp [innerBodyInstructions, execInstrBr, reg_pc, reg_set, r6, ext0']
      · refine store_valid _ _ _ _ 280 (16 + 8 * i) (by decide) (by omega) hi ?_
        simp [innerBodyInstructions, execInstrBr, reg_pc, reg_set, r6, ext0'])
  exact h

def rAddr (x : Nat) : BitVec 64 := wordAddress (workSlot 280) (16 + 8 * x)
def dAddr (x : Nat) : BitVec 64 := wordAddress (workSlot 281) (16 + 8 * x)

theorem rAddr_ne (x y : Nat) (hx : 16 + 8 * x ≤ 4096) (hy : 16 + 8 * y ≤ 4096) (h : x ≠ y) : rAddr x ≠ rAddr y :=
  wordAddress_ne 280 _ _ (by decide) hx hy (by omega)
theorem rAddr_dAddr (x y : Nat) (hx : 16 + 8 * x < 4096) (hy : 16 + 8 * y < 4096) : rAddr y ≠ dAddr x :=
  slots_ne 280 281 _ _ (by decide) (by decide) hy hx (by decide)

open ExactDivMath in
theorem run_inner (D : ℕ → ℕ) (q i Q : ℕ) (hq : q < B) (hD : ∀ j, D j < B) (hQ : 16 + 8 * Q + 8 ≤ 4096) :
    ∀ (count j : ℕ) (R : ℕ → ℕ) (c : ℕ) (state : State), i + j + count = Q → 0 < count →
      (∀ x, R x < B) → c < B →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1471) → state.getReg .x3 = mask32 →
      state.getReg .x5 = BitVec.ofNat 64 q → state.getReg .x4 = BitVec.ofNat 64 c →
      state.getReg .x6 = rAddr (i + j) → state.getReg .x8 = dAddr j → state.getReg .x11 = rAddr Q →
      (∀ x < Q, state.getMem (rAddr x) = BitVec.ofNat 64 (R x)) →
      (∀ x < Q, state.getMem (dAddr x) = BitVec.ofNat 64 (D x)) →
      ∃ finish steps, Runs Program.image state finish steps (17 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1485) ∧
        (∀ x < Q, finish.getMem (rAddr x) = BitVec.ofNat 64 ((inner D q i j count R c).1 x)) ∧
        (∀ address, (∀ x < Q, address ≠ rAddr x) → finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j R c state _ h; omega
  | succ count ih =>
    intro j R c state total _ hR hc pc r3 r5 r4 r6 r8 r11 memR memD
    have f1 := innerBody_fields state pc
    have run1 := run_innerBody state (i + j) j (by omega) (by omega) pc r6 r8
    let s1 := innerBody state
    have regs1 := f1.2.2.2.2.2
    have loadD : state.getMem (state.getReg .x8) = BitVec.ofNat 64 (D j) := by rw [r8]; exact memD j (by omega)
    have loadR : state.getMem (state.getReg .x6) = BitVec.ofNat 64 (R (i + j)) := by
      rw [r6]; exact memR _ (by omega)
    have values := inner_values q (D j) c (R (i + j)) hq (hD j) hc (hR _)
    simp only at values
    have low : innerLow state = BitVec.ofNat 64 q * BitVec.ofNat 64 (D j) + BitVec.ofNat 64 c &&& 0xFFFFFFFF#64 := by
      unfold innerLow; rw [loadD, r5, r4, r3]; rfl
    have newDigit : (state.getMem (state.getReg .x6) - innerLow state) &&& state.getReg .x3 =
        BitVec.ofNat 64 (stepDigit (R (i + j)) ((q * D j + c) % B)) := by
      rw [loadR, low, r3]; exact values.1
    have newCarry : s1.getReg .x4 = BitVec.ofNat 64 (stepCarry (R (i + j)) (q * D j + c)) := by
      rw [f1.2.1, loadR, low, loadD, r5, r4]; exact values.2
    set R' := Function.update R (i + j) (stepDigit (R (i + j)) ((q * D j + c) % B)) with hR'
    have hR'b : ∀ x, R' x < B := by
      intro x; by_cases hx : x = i + j
      · subst hx; simp [hR', stepDigit_lt]
      · rw [hR', Function.update_of_ne hx]; exact hR x
    have mem1 : ∀ x < Q, s1.getMem (rAddr x) = BitVec.ofNat 64 (R' x) := by
      intro x hx
      rw [f1.2.2.2.2.1]
      by_cases hxj : x = i + j
      · subst hxj; rw [if_pos r6.symm, newDigit, hR', Function.update_self]
      · rw [if_neg (by rw [r6]; exact rAddr_ne x (i + j) (by omega) (by omega) hxj), hR',
          Function.update_of_ne hxj, memR x hx]
    have frame1 : ∀ address, address ≠ rAddr (i + j) → s1.getMem address = state.getMem address := by
      intro address h; rw [f1.2.2.2.2.1, r6, if_neg h]
    have memD1 : ∀ x < Q, s1.getMem (dAddr x) = BitVec.ofNat 64 (D x) := by
      intro x hx
      rw [frame1 _ (rAddr_dAddr x (i + j) (by omega) (by omega)).symm, memD x hx]
    have x6 : s1.getReg .x6 = rAddr (i + j + 1) := by
      rw [f1.2.2.1, r6]; unfold rAddr; rw [wordAddress_add]; congr 1
    have x8 : s1.getReg .x8 = dAddr (j + 1) := by
      rw [f1.2.2.2.1, r8]; unfold dAddr; rw [wordAddress_add]; congr 1
    have x11 : s1.getReg .x11 = rAddr Q := by
      rw [regs1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11]
    have hc' := carry_bound q (D j) c (R (i + j)) hq (hD j) hc (hR _)
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x11 := by rw [x6, x11, show i + j + 1 = Q by omega]
      have run2 := run_bne_fall s1 1484 .x6 .x11 _ f1.1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_⟩
      · intro x hx
        rw [mem_pc, mem1 x hx]
        simp [ExactDivMath.inner, hR']
      · intro address outside
        rw [mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h8 h9 h13 h15
        rw [reg_pc, regs1 reg h4 h6 h8 h9 h13 h15]
    · have different : s1.getReg .x6 ≠ s1.getReg .x11 := by
        rw [x6, x11]; exact rAddr_ne _ _ (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 1484 .x6 .x11 _ f1.1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-52)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1471) := by
        show (innerBody state).pc + signExtend13 (BitVec.ofInt 13 (-52)) = _
        rw [f1.1]; decide
      obtain ⟨finish, steps, run3, p3, mem3, frame3, regs3⟩ :=
        ih (j + 1) R' _ s2 (by omega) (by omega) hR'b hc' pc2
        (by rw [reg_pc, regs1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [reg_pc, regs1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5])
        (by rw [reg_pc, newCarry])
        (by rw [reg_pc, x6, Nat.add_assoc]) (by rw [reg_pc, x8]) (by rw [reg_pc, x11])
        (by intro x hx; rw [mem_pc, mem1 x hx]) (by intro x hx; rw [mem_pc, memD1 x hx])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 16 + 1 + 17 * count = 17 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, ?_, ?_, ?_⟩
      · intro x hx
        rw [mem3 x hx]
        rfl
      · intro address outside
        rw [frame3 address outside, mem_pc, frame1 address (outside _ (by omega))]
      · intro reg h4 h6 h8 h9 h13 h15
        rw [regs3 reg h4 h6 h8 h9 h13 h15, reg_pc, regs1 reg h4 h6 h8 h9 h13 h15]

/-! ### The outer Hensel loop -/

def outerHeadInstructions : List Instr :=
  [.LD .x13 .x12 0, .MUL .x5 .x13 .x7, .AND .x5 .x5 .x3, .SD .x14 .x5 0, .ADDI .x14 .x14 8,
   .ADDI .x6 .x12 0, .LUI .x8 537, .ADDI .x8 .x8 16, .ADDI .x4 .x0 0]
def outerHead (state : State) : State := outerHeadInstructions.foldl execInstrBr state

theorem outerHead_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1462)) :
    (outerHead state).pc = BitVec.ofNat 64 (4096 + 4 * 1471) ∧
    (outerHead state).getReg .x5 = (state.getMem (state.getReg .x12) * state.getReg .x7) &&& state.getReg .x3 ∧
    (outerHead state).getReg .x14 = state.getReg .x14 + 8#64 ∧
    (outerHead state).getReg .x6 = state.getReg .x12 ∧
    (outerHead state).getReg .x8 = dAddr 0 ∧
    (outerHead state).getReg .x4 = BitVec.ofNat 64 0 ∧
    (∀ address, (outerHead state).getMem address =
      if address = state.getReg .x14 then (state.getMem (state.getReg .x12) * state.getReg .x7) &&& state.getReg .x3
      else state.getMem address) ∧
    (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 →
      (outerHead state).getReg reg = state.getReg reg) := by
  simp only [outerHead, outerHeadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, BitVec.add_zero, reg_zero, lui537, dAddr, slot281,
    wordAddress]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | bv_omega)
  intro reg h4 h5 h6 h8 h13 h14; cases reg <;> simp_all [reg_zero]

theorem run_outerHead (state : State) (dest i : Nat) (hd : dest < 288) (hi : 16 + 8 * i + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1462))
    (r12 : state.getReg .x12 = rAddr i)
    (r14 : state.getReg .x14 = wordAddress (workSlot dest) (16 + 8 * i)) :
    Runs Program.image state (outerHead state) 9 12 := by
  have h := run_pathPriced outerHeadInstructions
    [1462,1463,1464,1465,1466,1467,1468,1469,1470] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [outerHeadInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ 280 (16 + 8 * i) (by decide) (by omega) hi ?_
        simp [outerHeadInstructions, r12, ext0', rAddr]
      all_goals try rfl
      · refine store_valid _ _ _ _ dest (16 + 8 * i) hd (by omega) hi ?_
        simp [outerHeadInstructions, execInstrBr, reg_pc, reg_set, r14, ext0'])
  exact h

def outerTail (state : State) : State := execInstrBr state (.ADDI .x12 .x12 8)

def outerCycles : Nat → Nat
  | 0 => 0
  | count + 1 => 12 + 17 * (count + 1) + 2 + outerCycles count

theorem quotientDigit (r : Nat) (v : BitVec 64) (hr : r < 2 ^ 32) :
    (BitVec.ofNat 64 r * v) &&& mask32 = BitVec.ofNat 64 (r * v.toNat % 2 ^ 32) := by
  unfold mask32
  rw [and_mask32, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := r) (by omega),
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 64)]

open ExactDivMath in
theorem outer_frame (D : ℕ → ℕ) (inv Q : ℕ) : ∀ (count i : ℕ) (R qd : ℕ → ℕ) (x : ℕ), x < i →
    (outer D inv Q i count R qd).2 x = qd x := by
  intro count
  induction count with
  | zero => intro i R qd x _; rfl
  | succ count ih =>
    intro i R qd x hx
    simp only [outer]
    rw [ih (i + 1) _ _ x (by omega)]
    simp only [outerStep]
    rw [Function.update_of_ne (by omega)]

open ExactDivMath in
theorem run_outer (D : ℕ → ℕ) (inv : BitVec 64) (Q dest : ℕ) (hd : dest < 280) (hD : ∀ j, D j < B)
    (hQ : 16 + 8 * Q + 8 ≤ 4096) :
    ∀ (count i : ℕ) (R qd : ℕ → ℕ) (state : State), i + count = Q → 0 < count →
      (∀ x, R x < B) →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 1462) → state.getReg .x3 = mask32 →
      state.getReg .x7 = inv → state.getReg .x11 = rAddr Q → state.getReg .x12 = rAddr i →
      state.getReg .x14 = wordAddress (workSlot dest) (16 + 8 * i) →
      (∀ x < Q, state.getMem (rAddr x) = BitVec.ofNat 64 (R x)) →
      (∀ x < Q, state.getMem (dAddr x) = BitVec.ofNat 64 (D x)) →
      ∃ finish steps, Runs Program.image state finish steps (outerCycles count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 1487) ∧
        finish.getReg .x14 = wordAddress (workSlot dest) (16 + 8 * Q) ∧
        (∀ x, i ≤ x → x < Q → finish.getMem (wordAddress (workSlot dest) (16 + 8 * x)) =
          BitVec.ofNat 64 ((outer D inv.toNat Q i count R qd).2 x)) ∧
        (∀ address, (∀ x < Q, address ≠ rAddr x) →
          (∀ x, i ≤ x → x < Q → address ≠ wordAddress (workSlot dest) (16 + 8 * x)) →
          finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 → reg ≠ .x13 →
          reg ≠ .x14 → reg ≠ .x15 → finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro i R qd state _ h; omega
  | succ count ih =>
    intro i R qd state total _ hR pc r3 r7 r11 r12 r14 memR memD
    have hdest : dest < 288 := by omega
    have f1 := outerHead_fields state pc
    have run1 := run_outerHead state dest i hdest (by omega) pc r12 r14
    let s1 := outerHead state
    have regs1 := f1.2.2.2.2.2.2.2
    set qi := R i * inv.toNat % B with hqi
    have hq : qi < B := Nat.mod_lt _ B_pos
    have digit : (state.getMem (state.getReg .x12) * state.getReg .x7) &&& state.getReg .x3 =
        BitVec.ofNat 64 qi := by
      rw [r12, memR i (by omega), r7, r3, quotientDigit _ _ (hR i)]; rfl
    have destNe : ∀ x, 16 + 8 * x < 4096 → wordAddress (workSlot dest) (16 + 8 * i) ≠ rAddr x := by
      intro x hx; exact slots_ne dest 280 _ _ hdest (by decide) (by omega) hx (by omega)
    have destNeD : ∀ x, 16 + 8 * x < 4096 → wordAddress (workSlot dest) (16 + 8 * i) ≠ dAddr x := by
      intro x hx; exact slots_ne dest 281 _ _ hdest (by decide) (by omega) hx (by omega)
    have memR1 : ∀ x < Q, s1.getMem (rAddr x) = BitVec.ofNat 64 (R x) := by
      intro x hx; rw [f1.2.2.2.2.2.2.1, r14, if_neg (destNe x (by omega)).symm, memR x hx]
    have memD1 : ∀ x < Q, s1.getMem (dAddr x) = BitVec.ofNat 64 (D x) := by
      intro x hx; rw [f1.2.2.2.2.2.2.1, r14, if_neg (destNeD x (by omega)).symm, memD x hx]
    -- the inner loop
    obtain ⟨s2, steps2, run2, p2, mem2, frame2, regs2⟩ :=
      run_inner D qi i Q hq hD hQ (Q - i) 0 R 0 s1 (by omega) (by omega) hR B_pos f1.1
        (by rw [regs1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r3])
        (by rw [f1.2.1, digit]) f1.2.2.2.2.2.1
        (by rw [f1.2.2.2.1, r12, Nat.add_zero]) f1.2.2.2.2.1
        (by rw [regs1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11])
        memR1 memD1
    -- the tail
    have run3 : Runs Program.image s2 (outerTail s2) 1 1 :=
      Runs.ordinary (fetch_of_code _ _ 1485 (.base (.ADDI .x12 .x12 8)) (by decide) p2 rfl) rfl
    let s3 := outerTail s2
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1486) := by
      show s2.pc + 4#64 = _; rw [p2]; rfl
    have x12 : s3.getReg .x12 = rAddr (i + 1) := by
      show (s2.setReg .x12 (s2.getReg .x12 + signExtend12 8)).getReg .x12 = _
      rw [reg_set, if_neg (by decide), if_pos rfl,
        regs2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12, ext8]
      unfold rAddr; rw [wordAddress_add, show 16 + 8 * i + 8 = 16 + 8 * (i + 1) by ring]
    have regs3 : ∀ reg, reg ≠ .x12 → s3.getReg reg = s2.getReg reg := by
      intro reg h
      show (s2.setReg .x12 (s2.getReg .x12 + signExtend12 8)).getReg reg = _
      rw [reg_set]; split
      · subst_vars; rfl
      · first | rfl | rw [if_neg h]
    have mem3 : ∀ address, s3.getMem address = s2.getMem address := fun _ => rfl
    have x11 : s3.getReg .x11 = rAddr Q := by
      rw [regs3 .x11 (by decide), regs2 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11]
    have x14 : s3.getReg .x14 = wordAddress (workSlot dest) (16 + 8 * (i + 1)) := by
      rw [regs3 .x14 (by decide), regs2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        f1.2.2.1, r14, wordAddress_add, show 16 + 8 * i + 8 = 16 + 8 * (i + 1) by ring]
    have regs123 : ∀ reg, reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 →
        reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s3.getReg reg = state.getReg reg := by
      intro reg h4 h5 h6 h8 h9 h12 h13 h14 h15
      rw [regs3 reg h12, regs2 reg h4 h6 h8 h9 h13 h15, regs1 reg h4 h5 h6 h8 h13 h14]
    -- memory facts after this iteration
    have qmem3 : s3.getMem (wordAddress (workSlot dest) (16 + 8 * i)) = BitVec.ofNat 64 qi := by
      rw [mem3, frame2 _ (fun x hx => destNe x (by omega)), f1.2.2.2.2.2.2.1, r14, if_pos rfl, digit]
    have frame123 : ∀ address, (∀ x < Q, address ≠ rAddr x) →
        address ≠ wordAddress (workSlot dest) (16 + 8 * i) → s3.getMem address = state.getMem address := by
      intro address h1 h2
      rw [mem3, frame2 address h1, f1.2.2.2.2.2.2.1, r14, if_neg h2]
    have step : outerStep D inv.toNat Q i R qd =
        ((ExactDivMath.inner D qi i 0 (Q - i) R 0).1, Function.update qd i qi) := rfl
    by_cases last : count = 0
    · subst last
      have same : s3.getReg .x12 = s3.getReg .x11 := by rw [x12, x11, show i + 1 = Q by omega]
      have run4 := run_bne_fall s3 1486 .x12 .x11 _ pc3 (by decide) rfl same
      have run := ((run1.thenDo run2).thenDo run3).thenDo run4
      rw [show 12 + 17 * (Q - i) + 1 + 1 = outerCycles (0 + 1) by
        simp only [outerCycles]; rw [show Q - i = 0 + 1 by omega]] at run
      refine ⟨_, _, run, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x14, show i + 1 = Q by omega]
      · intro x hx1 hx2
        have : x = i := by omega
        subst this
        rw [mem_pc, qmem3]
        simp [outer, step]
      · intro address h1 h2
        rw [mem_pc, frame123 address h1 (h2 i (le_refl _) (by omega))]
      · intro reg h4 h5 h6 h8 h9 h12 h13 h14 h15
        rw [reg_pc, regs123 reg h4 h5 h6 h8 h9 h12 h13 h14 h15]
    · have different : s3.getReg .x12 ≠ s3.getReg .x11 := by
        rw [x12, x11]; exact rAddr_ne _ _ (by omega) (by omega) (by omega)
      have run4 := run_bne_taken s3 1486 .x12 .x11 _ pc3 (by decide) rfl different
      let s4 := s3.setPC (s3.pc + signExtend13 (BitVec.ofInt 13 (-96)))
      have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 1462) := by
        show s3.pc + signExtend13 (BitVec.ofInt 13 (-96)) = _
        rw [pc3]; decide
      have innerSpec := inner_spec D qi i hq hD (Q - i) 0 R 0 hR B_pos
      obtain ⟨finish, steps5, run5, p5, x14', q5, frame5, regs5⟩ :=
        ih (i + 1) (ExactDivMath.inner D qi i 0 (Q - i) R 0).1 (Function.update qd i qi) s4 (by omega) (by omega)
        innerSpec.1 pc4
        (by rw [reg_pc, regs123 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), r3])
        (by rw [reg_pc, regs123 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), r7])
        (by rw [reg_pc, x11]) (by rw [reg_pc, x12]) (by rw [reg_pc, x14])
        (by intro x hx; rw [mem_pc, mem3, mem2 x hx])
        (by intro x hx; rw [mem_pc, frame123 _ (fun y hy => (rAddr_dAddr x y (by omega) (by omega)).symm)
          (destNeD x (by omega)).symm, memD x hx])
      have run := (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5
      rw [show 12 + 17 * (Q - i) + 1 + 1 + outerCycles count = outerCycles (count + 1) by
        simp only [outerCycles]; rw [show Q - i = count + 1 by omega]] at run
      refine ⟨finish, _, run, p5, x14', ?_, ?_, ?_⟩
      · intro x hx1 hx2
        by_cases hxi : x = i
        · subst hxi
          rw [frame5 _ (fun y hy => destNe y (by omega)) (fun y hy1 hy2 =>
            wordAddress_ne dest _ _ hdest (by omega) (by omega) (by omega)), mem_pc, qmem3]
          simp only [outer]
          rw [outer_frame D inv.toNat Q count (x + 1) _ _ x (by omega)]
          simp [outerStep, hqi]
        · rw [q5 x (by omega) hx2]; rfl
      · intro address h1 h2
        rw [frame5 address h1 (fun y hy1 hy2 => h2 y (by omega) hy2), mem_pc,
          frame123 address h1 (h2 i (le_refl _) (by omega))]
      · intro reg h4 h5 h6 h8 h9 h12 h13 h14 h15
        rw [regs5 reg h4 h5 h6 h8 h9 h12 h13 h14 h15, reg_pc, regs123 reg h4 h5 h6 h8 h9 h12 h13 h14 h15]

/-! ### Trimming high zero digits and storing the length -/

def qAddr (dest x : Nat) : BitVec 64 := wordAddress (workSlot dest) (16 + 8 * x)

def trimLoad (state : State) : State := execInstrBr state (.LD .x13 .x14 (BitVec.ofInt 12 (-8)))
def trimAdvanceInstructions : List Instr :=
  [.ADDI .x14 .x14 (BitVec.ofInt 12 (-8)), .JAL .x0 (BitVec.ofInt 21 (-12))]
def trimAdvance (state : State) : State := trimAdvanceInstructions.foldl execInstrBr state

theorem extm8 : signExtend12 (BitVec.ofInt 12 (-8)) = -8#64 := by decide

theorem qAddr_pred (dest k : Nat) : qAddr dest (k + 1) + -8#64 = qAddr dest k := by
  unfold qAddr
  rw [show 16 + 8 * (k + 1) = (16 + 8 * k) + 8 by ring, ← wordAddress_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 8 + -8#64) = 0#64 from by decide, BitVec.add_zero]

theorem trimLoad_fields (state : State) :
    (trimLoad state).pc = state.pc + 4#64 ∧
    (trimLoad state).getReg .x13 = state.getMem (state.getReg .x14 + -8#64) ∧
    (∀ address, (trimLoad state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (trimLoad state).getReg reg = state.getReg reg) := by
  simp only [trimLoad, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, extm8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem trimAdvance_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1489)) :
    (trimAdvance state).pc = BitVec.ofNat 64 (4096 + 4 * 1487) ∧
    (trimAdvance state).getReg .x14 = state.getReg .x14 + -8#64 ∧
    (∀ address, (trimAdvance state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x14 → (trimAdvance state).getReg reg = state.getReg reg) := by
  simp only [trimAdvance, trimAdvanceInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, extm8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial | (simp [signExtend21]; done) | (simp [signExtend21]; rfl))
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_trimAdvance (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1489)) :
    Runs Program.image state (trimAdvance state) 2 2 := by
  apply run_path trimAdvanceInstructions [1489, 1490] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [trimAdvanceInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_trimLoad (state : State) (dest k : Nat) (hd : dest < 288) (hk : 16 + 8 * k + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1487)) (r14 : state.getReg .x14 = qAddr dest (k + 1)) :
    Runs Program.image state (trimLoad state) 1 1 :=
  Runs.ordinary (fetch_of_code _ _ 1487 (.base (.LD .x13 .x14 (BitVec.ofInt 12 (-8)))) (by decide) pc rfl)
    (load_valid state .x13 .x14 _ dest (16 + 8 * k) hd (by omega) hk (by rw [r14, extm8, qAddr_pred]; rfl))

/-- Trimming `m` zero digits below position `k`, stopping at a nonzero digit. -/
theorem run_trim (dest : Nat) (hd : dest < 288) : ∀ (m k : Nat) (state : State),
    16 + 8 * k ≤ 4096 → m < k →
    state.pc = BitVec.ofNat 64 (4096 + 4 * 1487) →
    state.getReg .x14 = qAddr dest k →
    (∀ z < m, state.getMem (qAddr dest (k - 1 - z)) = 0#64) →
    state.getMem (qAddr dest (k - 1 - m)) ≠ 0#64 →
    ∃ finish, Runs Program.image state finish (4 * m + 2) (4 * m + 2) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 1491) ∧
      finish.getReg .x14 = qAddr dest (k - m) ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x13 → reg ≠ .x14 → finish.getReg reg = state.getReg reg) := by
  intro m
  induction m with
  | zero =>
    intro k state room hk pc r14 _ nonzero
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have f1 := trimLoad_fields state
    have run1 := run_trimLoad state dest k' hd (by omega) pc r14
    have x13 : (trimLoad state).getReg .x13 = state.getMem (qAddr dest k') := by
      rw [f1.2.1, r14, qAddr_pred]
    have pc1 : (trimLoad state).pc = BitVec.ofNat 64 (4096 + 4 * 1488) := by rw [f1.1, pc]; rfl
    have run2 := run_bne_taken (trimLoad state) 1488 .x13 .x0 12 pc1 (by decide) rfl (by
      rw [x13, reg_zero]; simpa using nonzero)
    refine ⟨_, run1.thenDo run2, ?_, ?_, ?_, ?_⟩
    · rw [pc_set, pc1]; rfl
    · rw [reg_pc, f1.2.2.2 .x14 (by decide), r14]; simp
    · intro address; rw [mem_pc, f1.2.2.1]
    · intro reg h13 h14; rw [reg_pc, f1.2.2.2 reg h13]
  | succ m ih =>
    intro k state room hk pc r14 zeros nonzero
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have f1 := trimLoad_fields state
    have run1 := run_trimLoad state dest k' hd (by omega) pc r14
    have x13 : (trimLoad state).getReg .x13 = 0#64 := by
      rw [f1.2.1, r14, qAddr_pred]; simpa using zeros 0 (by omega)
    have pc1 : (trimLoad state).pc = BitVec.ofNat 64 (4096 + 4 * 1488) := by rw [f1.1, pc]; rfl
    have run2 := run_bne_fall (trimLoad state) 1488 .x13 .x0 12 pc1 (by decide) rfl (by rw [x13, reg_zero])
    set s2 := (trimLoad state).setPC (BitVec.ofNat 64 (4096 + 4 * (1488 + 1)))
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1489) := rfl
    have f3 := trimAdvance_fields s2 pc2
    have run3 := run_trimAdvance s2 pc2
    have r14' : (trimAdvance s2).getReg .x14 = qAddr dest k' := by
      rw [f3.2.1, reg_pc, f1.2.2.2 .x14 (by decide), r14, qAddr_pred]
    have mem3 : ∀ address, (trimAdvance s2).getMem address = state.getMem address := by
      intro address; rw [f3.2.2.1, mem_pc, f1.2.2.1]
    obtain ⟨finish, run4, p4, x14', m4, r4⟩ := ih k' (trimAdvance s2) (by omega) (by omega) f3.1 r14'
      (by intro z hz; rw [mem3, show k' - 1 - z = k' + 1 - 1 - (z + 1) by omega]; exact zeros (z + 1) (by omega))
      (by rw [mem3, show k' - 1 - m = k' + 1 - 1 - (m + 1) by omega]; exact nonzero)
    have run := ((run1.thenDo run2).thenDo run3).thenDo run4
    rw [show 1 + 1 + 2 + (4 * m + 2) = 4 * (m + 1) + 2 by ring] at run
    refine ⟨finish, run, p4, ?_, ?_, ?_⟩
    · rw [x14', show k' - m = k' + 1 - (m + 1) by omega]
    · intro address; rw [m4, mem3]
    · intro reg h13 h14
      rw [r4 reg h13 h14, f3.2.2.2 reg h14, reg_pc, f1.2.2.2 reg h13]

def lengthInstructions : List Instr :=
  [.SUB .x13 .x14 .x10, .ADDI .x13 .x13 (BitVec.ofInt 12 (-16)), .SRLI .x13 .x13 3, .SD .x10 .x13 8,
   .JALR .x0 .x1 0]
def lengthEnd (state : State) : State := lengthInstructions.foldl execInstrBr state

theorem extm16 : signExtend12 (BitVec.ofInt 12 (-16)) = -16#64 := by decide

theorem lengthEnd_fields (state : State) (dest len : Nat) (hd : dest < 288) (hlen : 16 + 8 * len ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1491))
    (r10 : state.getReg .x10 = workSlot dest) (r14 : state.getReg .x14 = qAddr dest len) :
    (lengthEnd state).pc = state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address, (lengthEnd state).getMem address =
      if address = workSlot dest + 8#64 then BitVec.ofNat 64 len else state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (lengthEnd state).getReg reg = state.getReg reg) := by
  simp only [lengthEnd, lengthInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero, reg_zero, extm16, r10, r14]
  have value : (qAddr dest len - workSlot dest + -16#64) >>> (3 : BitVec 6).toNat = BitVec.ofNat 64 len := by
    unfold qAddr wordAddress
    rw [show workSlot dest + BitVec.ofNat 64 (16 + 8 * len) - workSlot dest + -16#64 =
      BitVec.ofNat 64 (8 * len) by
        rw [show 16 + 8 * len = 8 * len + 16 by ring, ← BitVec.ofNat_add_ofNat]
        ring]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have : (3 : BitVec 6).toNat = 3 := rfl
    rw [this]
    omega
  refine ⟨?_, ?_, ?_⟩
  · first | rfl | trivial
  · intro address; rw [value]
  · intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_length (state : State) (dest : Nat) (hd : dest < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1491)) (r10 : state.getReg .x10 = workSlot dest) :
    Runs Program.image state (lengthEnd state) 5 5 := by
  apply run_path lengthInstructions [1491,1492,1493,1494,1495] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [lengthInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    all_goals try rfl
    refine store_valid _ _ _ _ dest 8 hd (by decide) (by decide) ?_
    simp [lengthInstructions, execInstrBr, reg_pc, reg_set, r10, ext8', wordAddress]
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.ExactDiv
