import RiscvCandidate.FzRoutineD

/-!
Fused later-row path, main part A: end-state fields of the dispatch, operand-load, stash and sign
segments.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem W280 : workSlot 280 = 0x218000#64 := by decide
theorem W282 : workSlot 282 = 0x21A000#64 := by decide
theorem sxm8 : signExtend12 (BitVec.ofInt 12 (-8)) = 0xFFFFFFFFFFFFFFF8#64 := by decide
theorem sxm16 : signExtend12 (BitVec.ofInt 12 (-16)) = 0xFFFFFFFFFFFFFFF0#64 := by decide
theorem sxm40 : signExtend12 (BitVec.ofInt 12 (-40)) = 0xFFFFFFFFFFFFFFD8#64 := by decide
theorem sx0 : signExtend12 (0 : BitVec 12) = 0#64 := by decide
theorem sx1 : signExtend12 (1 : BitVec 12) = 1#64 := by decide
theorem sx8 : signExtend12 (8 : BitVec 12) = 8#64 := by decide
theorem sx16 : signExtend12 (16 : BitVec 12) = 16#64 := by decide
theorem sx24 : signExtend12 (24 : BitVec 12) = 24#64 := by decide
theorem sx32 : signExtend12 (32 : BitVec 12) = 32#64 := by decide
theorem sx40 : signExtend12 (40 : BitVec 12) = 40#64 := by decide
theorem sx48 : signExtend12 (48 : BitVec 12) = 48#64 := by decide
theorem sx63 : signExtend12 (63 : BitVec 12) = 63#64 := by decide
theorem sx64 : signExtend12 (64 : BitVec 12) = 64#64 := by decide
theorem sx72 : signExtend12 (72 : BitVec 12) = 72#64 := by decide
theorem sx80 : signExtend12 (80 : BitVec 12) = 80#64 := by decide
theorem sx88 : signExtend12 (88 : BitVec 12) = 88#64 := by decide

def okBit (L : BitVec 64) : BitVec 64 := if L.ult (signExtend12 3) = true then 1 else 0

def mval (L w0 w1 : BitVec 64) : BitVec 64 :=
  (w0 &&& 0 - if BitVec.ult 0 L = true then 1 else 0) |||
    (w1 &&& 0 - L >>> (1 : BitVec 6).toNat) <<< (32 : BitVec 6).toNat

def dval (L w0 w1 : BitVec 64) : BitVec 64 :=
  w0 ||| (w1 &&& 0 - L >>> (1 : BitVec 6).toNat) <<< (32 : BitVec 6).toNat

set_option maxRecDepth 100000 in
theorem fzP1End_fields (s : State) :
    (fzP1End s).pc = s.pc + 68#64 ∧
    (fzP1End s).getReg .x11 = okBit (s.getMem (s.getReg .x25 + 8#64)) &&& okBit (s.getMem (s.getReg .x26 + 8#64)) &&&
      okBit (s.getMem (s.getReg .x13 + 8#64)) &&& okBit (s.getMem (s.getReg .x27 + 8#64)) &&&
      okBit (s.getMem (s.getReg .x28 + 8#64)) &&& okBit (s.getMem (s.getReg .x14 + 8#64)) ∧
    (fzP1End s).getReg .x3 = s.getMem (s.getReg .x25 + 8#64) ∧
    (fzP1End s).getReg .x4 = s.getMem (s.getReg .x26 + 8#64) ∧
    (fzP1End s).getReg .x5 = s.getMem (s.getReg .x13 + 8#64) ∧
    (fzP1End s).getReg .x6 = s.getMem (s.getReg .x27 + 8#64) ∧
    (fzP1End s).getReg .x7 = s.getMem (s.getReg .x28 + 8#64) ∧
    (fzP1End s).getReg .x8 = s.getMem (s.getReg .x14 + 8#64) ∧
    (∀ address, (fzP1End s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
      (fzP1End s).getReg reg = s.getReg reg) := by
  simp only [fzP1End, fzP1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, sx8]
  refine ⟨by bv_omega, rfl, trivial, trivial, trivial, trivial, trivial, trivial, fun _ => by first | trivial | rfl, ?_⟩
  intro reg h3 h4 h5 h6 h7 h8 h11 h12
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h4, h5, h6, h7, h8, h11, h12, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem fzAEnd_fields (s : State) :
    (fzAEnd s).pc = s.pc + 132#64 ∧
    (fzAEnd s).getReg .x10 = workSlot 280 ∧ (fzAEnd s).getReg .x9 = workSlot 282 ∧
    (fzAEnd s).getReg .x15 = workSlot 280 ∧
    (fzAEnd s).getReg .x3 = mval (s.getReg .x3) (s.getMem (s.getReg .x25 + 16#64)) (s.getMem (s.getReg .x25 + 24#64)) ∧
    (fzAEnd s).getReg .x4 = mval (s.getReg .x4) (s.getMem (s.getReg .x26 + 16#64)) (s.getMem (s.getReg .x26 + 24#64)) ∧
    (fzAEnd s).getReg .x5 = mval (s.getReg .x5) (s.getMem (s.getReg .x13 + 16#64)) (s.getMem (s.getReg .x13 + 24#64)) ∧
    (∀ address, (fzAEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x15 → (fzAEnd s).getReg reg = s.getReg reg) := by
  simp only [fzAEnd, fzAInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, sx16, sx24, reg_zero]
  refine ⟨by bv_omega, by decide, by decide, by decide, rfl, rfl, rfl, fun _ => by first | trivial | rfl, ?_⟩
  intro reg h1 h3 h4 h5 h9 h10 h11 h12 h15
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h1, h3, h4, h5, h9, h10, h11, h12, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem fzBEnd_fields (s : State) :
    (fzBEnd s).pc = s.pc + 108#64 ∧
    (fzBEnd s).getReg .x6 = mval (s.getReg .x6) (s.getMem (s.getReg .x27 + 16#64)) (s.getMem (s.getReg .x27 + 24#64)) ∧
    (fzBEnd s).getReg .x7 = mval (s.getReg .x7) (s.getMem (s.getReg .x28 + 16#64)) (s.getMem (s.getReg .x28 + 24#64)) ∧
    (fzBEnd s).getReg .x8 = dval (s.getReg .x8) (s.getMem (s.getReg .x14 + 16#64)) (s.getMem (s.getReg .x14 + 24#64)) ∧
    (∀ address, (fzBEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
      (fzBEnd s).getReg reg = s.getReg reg) := by
  simp only [fzBEnd, fzBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, sx16, sx24, reg_zero]
  refine ⟨by bv_omega, rfl, rfl, rfl, fun _ => by first | trivial | rfl, ?_⟩
  intro reg h1 h6 h7 h8 h11 h12
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h1, h6, h7, h8, h11, h12, ↓reduceIte]

theorem W281 : workSlot 281 = 0x219000#64 := by decide
theorem wa80 : wordAddress (workSlot 280) 80 = 2195536#64 := by decide
theorem wa72 : wordAddress (workSlot 280) 72 = 2195528#64 := by decide
theorem wa88 : wordAddress (workSlot 280) 88 = 2195544#64 := by decide
theorem wa64 : wordAddress (workSlot 280) 64 = 2195520#64 := by decide
theorem wa32 : wordAddress (workSlot 280) 32 = 2195488#64 := by decide
theorem wa24 : wordAddress (workSlot 280) 24 = 2195480#64 := by decide
theorem wa16 : wordAddress (workSlot 280) 16 = 2195472#64 := by decide
theorem wa8 : wordAddress (workSlot 280) 8 = 2195464#64 := by decide
theorem wa0 : wordAddress (workSlot 280) 0 = 2195456#64 := by decide
theorem c4088 : ExactDiv.cAddr 4088 = 2203640#64 := by decide
theorem c4080 : ExactDiv.cAddr 4080 = 2203632#64 := by decide
theorem c4056 : ExactDiv.inv64Addr = 2203608#64 := by decide

set_option maxRecDepth 100000 in
theorem fzCEnd_fields (s : State) (r9 : s.getReg .x9 = workSlot 282) (r10 : s.getReg .x10 = workSlot 280)
    (r14 : s.getReg .x14 = workSlot 273) :
    (fzCEnd s).pc = s.pc + 68#64 ∧
    (∀ a, (fzCEnd s).getMem a =
      if a = wordAddress (workSlot 280) 80 then
        (s.getMem (ExactDiv.cAddr 4088) + (s.getMem (ExactDiv.cAddr 4080) - workSlot 273 + 0xFFFFFFFFFFFFFFF0#64) <<< (2 : BitVec 6).toNat)
          ^^^ 63#64
      else if a = wordAddress (workSlot 280) 72 then
        s.getMem (ExactDiv.cAddr 4088) + (s.getMem (ExactDiv.cAddr 4080) - workSlot 273 + 0xFFFFFFFFFFFFFFF0#64) <<< (2 : BitVec 6).toNat
      else if a = wordAddress (workSlot 280) 88 then s.getMem ExactDiv.inv64Addr
      else if a = wordAddress (workSlot 280) 64 then s.getReg .x8
      else if a = wordAddress (workSlot 280) 32 then s.getReg .x4
      else if a = wordAddress (workSlot 280) 24 then s.getReg .x7
      else if a = wordAddress (workSlot 280) 16 then s.getReg .x5
      else if a = wordAddress (workSlot 280) 8 then s.getReg .x6
      else if a = wordAddress (workSlot 280) 0 then s.getReg .x3
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → (fzCEnd s).getReg reg = s.getReg reg) := by
  refine ⟨?_, fun a => ?_, ?_⟩
  · simp only [fzCEnd, fzCInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
      reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
      reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, BitVec.reduceEq, r9, r10, r14, W280, W282, sxm8, sxm16,
      sxm40, sx0, sx8, sx16, sx24, sx32, sx40, sx48, sx63, sx64, sx72, sx80, sx88]
    bv_omega
  · rw [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, c4088, c4080, c4056]
    simp only [fzCEnd, fzCInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
      reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
      reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, BitVec.reduceEq, r9, r10, r14, W280, W282, sxm8, sxm16,
      sxm40, sx0, sx8, sx16, sx24, sx32, sx40, sx48, sx63, sx64, sx72, sx80, sx88]
  · simp only [fzCEnd, fzCInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
      reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
      reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, BitVec.reduceEq, r9, r10, r14, W280, W282, sxm8, sxm16,
      sxm40, sx0, sx8, sx16, sx24, sx32, sx40, sx48, sx63, sx64, sx72, sx80, sx88]
    intro reg h1 h11 h12
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h1, h11, h12, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem fzSEnd_fields (s : State) :
    (fzSEnd s).pc = s.pc + 52#64 ∧
    (fzSEnd s).getReg .x7 = s.getMem (s.getReg .x25) ^^^ s.getMem (s.getReg .x27) ∧
    (fzSEnd s).getReg .x8 = s.getMem (s.getReg .x13) ^^^ s.getMem (s.getReg .x28) ∧
    (fzSEnd s).getReg .x9 = s.getReg .x28 ∧
    (∀ a, (fzSEnd s).getMem a =
      if a = s.getReg .x10 + 48#64 then s.getMem (s.getReg .x28) ^^^ s.getMem (s.getReg .x26)
      else if a = s.getReg .x10 + 40#64 then s.getMem (s.getReg .x13) ^^^ s.getMem (s.getReg .x27) ^^^ 1#64
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      (fzSEnd s).getReg reg = s.getReg reg) := by
  simp only [fzSEnd, fzSInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, reg_zero, sx0, sx1, sx40, sx48, BitVec.add_zero]
  refine ⟨by bv_omega, by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rw [ExactDiv.ext0, BitVec.add_zero], fun a => by first | trivial | rfl, ?_⟩
  intro reg h3 h4 h5 h6 h7 h8 h9
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem fzEEnd_fields (s : State) :
    (fzEEnd s).pc = s.pc + 20#64 ∧
    (fzEEnd s).getReg .x7 = s.getMem (s.getReg .x10 + 40#64) ∧
    (fzEEnd s).getReg .x8 = s.getMem (s.getReg .x10 + 48#64) ∧
    (fzEEnd s).getReg .x10 = s.getReg .x10 + 8#64 ∧
    (fzEEnd s).getReg .x9 = s.getReg .x27 ∧
    (fzEEnd s).getReg .x15 = workSlot 280 ∧
    (∀ a, (fzEEnd s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x15 →
      (fzEEnd s).getReg reg = s.getReg reg) := by
  simp only [fzEEnd, fzEInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, reg_zero, sx40, sx48, sx8]
  refine ⟨by bv_omega, by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rw [ExactDiv.ext0, BitVec.add_zero], by decide,
    fun _ => by first | trivial | rfl, ?_⟩
  intro reg h7 h8 h9 h10 h15
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h7, h8, h9, h10, h15, ↓reduceIte]

end HermiteSVP.RiscvCandidate.Fz
