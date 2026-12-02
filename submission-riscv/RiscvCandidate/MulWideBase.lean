import RiscvCandidate.ProgramNormalize
import RiscvCandidate.MulWideMath

/-!
Generic machine-step helpers for the `mul64` block (independent of the main
workspace layer, so that the multiplication call can be proved below it).
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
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


theorem run_bltu_taken (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 offset)))
    (less : BitVec.ult (state.getReg rs1) (state.getReg rs2) = true) :
    Runs Program.image state (state.setPC (state.pc + signExtend13 offset)) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (state.pc + signExtend13 offset)) (by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, less])
  simpa [instructionCycles] using h

theorem run_bltu_fall (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (Program.image.code[index]?).bind decodeInstruction = some (.base (.BLTU rs1 rs2 offset)))
    (notLess : BitVec.ult (state.getReg rs1) (state.getReg rs2) = false) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state index _ bounded pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, notLess,
        Bool.false_eq_true, ↓reduceIte, pc]
      congr 2
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1)
  simpa [instructionCycles] using h

/-! ### Addresses inside one safe slot -/

theorem wa_add (base : BitVec 64) (a b : Nat) :
    wordAddress base a + BitVec.ofNat 64 b = wordAddress base (a + b) := by
  unfold wordAddress; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem wa_ult {base : BitVec 64} (safe : SlotSafe base) (p q : Nat) (hp : p ≤ 4096) (hq : q ≤ 4096) :
    BitVec.ult (wordAddress base p) (wordAddress base q) = decide (p < q) := by
  simp only [BitVec.ult, wordAddress_toNat safe p hp, wordAddress_toNat safe q hq]
  simp

theorem wa_ne {base : BitVec 64} (safe : SlotSafe base) (p q : Nat) (hp : p ≤ 4096) (hq : q ≤ 4096)
    (h : p ≠ q) : wordAddress base p ≠ wordAddress base q := by
  intro e; exact h ((wordAddress_injective safe p q hp hq).1 e)

theorem wa_sep {first second : BitVec 64} (fs : SlotSafe first) (ss : SlotSafe second)
    (disjoint : SlotsDisjoint first second) (p q : Nat) (hp : p < 4096) (hq : q < 4096) :
    wordAddress first p ≠ wordAddress second q :=
  wordAddress_separate fs ss disjoint p q hp hq

theorem load_ok (state : State) (rd rs : Reg) (off : BitVec 12) (base : BitVec 64) (offset : Nat)
    (safe : SlotSafe base) (aligned : offset % 8 = 0) (room : offset + 8 ≤ 4096)
    (address : state.getReg rs + signExtend12 off = wordAddress base offset) :
    ordinaryStep state (.base (.LD rd rs off)) = some (execInstrBr state (.LD rd rs off)) := by
  change (if accessValid (state.getReg rs + signExtend12 off) 8 then some _ else none) = _
  rw [address, wordAddress_access safe offset aligned room]
  rfl

theorem store_ok (state : State) (rs1 rs2 : Reg) (off : BitVec 12) (base : BitVec 64) (offset : Nat)
    (safe : SlotSafe base) (aligned : offset % 8 = 0) (room : offset + 8 ≤ 4096)
    (address : state.getReg rs1 + signExtend12 off = wordAddress base offset) :
    ordinaryStep state (.base (.SD rs1 rs2 off)) = some (execInstrBr state (.SD rs1 rs2 off)) := by
  change (if accessValid (state.getReg rs1 + signExtend12 off) 8 then some _ else none) = _
  rw [address, wordAddress_access safe offset aligned room]
  rfl

theorem extm1 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
theorem ext24 : signExtend12 (24 : BitVec 12) = 24#64 := by decide
theorem ext1 : signExtend12 (1 : BitVec 12) = 1#64 := by decide

end HermiteSVP.RiscvCandidate.MulWide
