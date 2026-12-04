import RiscvCandidate.Fz2RoutineF
import RiscvCandidate.FzMainC

/-!
Mid fused later-row path, main part A: end-state fields of the dispatch, the four-limb operand
loads, the stash and the sign segments (image words 3789..3943).
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem luiv : BitVec.signExtend 64 (BitVec.zeroExtend 32 (536 : BitVec 20) <<< 12) = 2195456#64 := by decide
theorem W273 : workSlot 273 = 2166784#64 := by decide
theorem W274 : workSlot 274 = 2170880#64 := by decide
theorem sx56 : signExtend12 (56 : BitVec 12) = 56#64 := by decide
theorem sx96 : signExtend12 (96 : BitVec 12) = 96#64 := by decide
theorem sx104 : signExtend12 (104 : BitVec 12) = 104#64 := by decide
theorem sx112 : signExtend12 (112 : BitVec 12) = 112#64 := by decide
theorem sx120 : signExtend12 (120 : BitVec 12) = 120#64 := by decide
theorem sx128 : signExtend12 (128 : BitVec 12) = 128#64 := by decide
theorem sx136 : signExtend12 (136 : BitVec 12) = 136#64 := by decide

/-- Low word of the masked four-limb load. -/
def m4lo (L w0 w1 : BitVec 64) : BitVec 64 :=
  (w0 &&& 0 - if BitVec.ult 0 L = true then 1 else 0) |||
    (w1 &&& (if L.ult (signExtend12 2) = true then 1 else 0) + signExtend12 (BitVec.ofInt 12 (-1))) <<< (32 : BitVec 6).toNat

/-- High word of the masked four-limb load. -/
def m4hi (L w2 w3 : BitVec 64) : BitVec 64 :=
  (w2 &&& (if L.ult (signExtend12 3) = true then 1 else 0) + signExtend12 (BitVec.ofInt 12 (-1))) |||
    (w3 &&& 0 - L >>> (2 : BitVec 6).toNat) <<< (32 : BitVec 6).toNat

def okBit4 (L : BitVec 64) : BitVec 64 := if L.ult (signExtend12 5) = true then 1 else 0

set_option maxRecDepth 100000 in
theorem mdCEnd_fields (s : State) :
    (mdCEnd s).pc = s.pc + 44#64 ∧
    (mdCEnd s).getReg .x11 = okBit4 (s.getReg .x3) &&& okBit4 (s.getReg .x4) &&& okBit4 (s.getReg .x6) &&&
      okBit4 (s.getReg .x7) &&& okBit (s.getReg .x5) &&& okBit (s.getReg .x8) ∧
    (∀ address, (mdCEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x11 → reg ≠ .x12 → (mdCEnd s).getReg reg = s.getReg reg) := by
  simp only [mdCEnd, mdCInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte]
  refine ⟨by bv_omega, rfl, fun _ => by first | trivial | rfl, ?_⟩
  intro reg h11 h12
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h11, h12, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem mdL1End_fields (s : State) (A P : BitVec 64)
    (r25 : s.getReg .x25 = A) (r27 : s.getReg .x27 = P)
    (n1 : A + 32#64 ≠ 2195456#64) (n2 : A + 40#64 ≠ 2195456#64)
    (n3 : P + 16#64 ≠ 2195456#64) (n4 : P + 24#64 ≠ 2195456#64) (n5 : P + 32#64 ≠ 2195456#64) (n6 : P + 40#64 ≠ 2195456#64)
    (n7 : P + 16#64 ≠ 2195464#64) (n8 : P + 24#64 ≠ 2195464#64) (n9 : P + 32#64 ≠ 2195464#64) (n10 : P + 40#64 ≠ 2195464#64)
    (n11 : P + 32#64 ≠ 2195472#64) (n12 : P + 40#64 ≠ 2195472#64) :
    (mdL1End s).pc = s.pc + 184#64 ∧
    (mdL1End s).getReg .x10 = workSlot 280 ∧ (mdL1End s).getReg .x9 = workSlot 282 ∧
    (∀ a, (mdL1End s).getMem a =
      if a = 2195480#64 then m4hi (s.getReg .x6) (s.getMem (P + 32#64)) (s.getMem (P + 40#64))
      else if a = 2195472#64 then m4lo (s.getReg .x6) (s.getMem (P + 16#64)) (s.getMem (P + 24#64))
      else if a = 2195464#64 then m4hi (s.getReg .x3) (s.getMem (A + 32#64)) (s.getMem (A + 40#64))
      else if a = 2195456#64 then m4lo (s.getReg .x3) (s.getMem (A + 16#64)) (s.getMem (A + 24#64))
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → (mdL1End s).getReg reg = s.getReg reg) := by
  simp only [mdL1End, mdL1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, r25, r27, sx0, sx8, sx16, sx24, sx32, sx40, luiv,
    n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
  refine ⟨by bv_omega, by decide, by decide, fun a => rfl, ?_⟩
  · intro reg h1 h9 h10 h11 h12
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h1, h9, h10, h11, h12, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem mdL2End_fields (s : State) (B E : BitVec 64)
    (r28 : s.getReg .x28 = B) (r26 : s.getReg .x26 = E) (r10 : s.getReg .x10 = 2195456#64)
    (n1 : B + 32#64 ≠ 2195504#64) (n2 : B + 40#64 ≠ 2195504#64)
    (n3 : E + 16#64 ≠ 2195504#64) (n4 : E + 24#64 ≠ 2195504#64) (n5 : E + 32#64 ≠ 2195504#64) (n6 : E + 40#64 ≠ 2195504#64)
    (n7 : E + 16#64 ≠ 2195512#64) (n8 : E + 24#64 ≠ 2195512#64) (n9 : E + 32#64 ≠ 2195512#64) (n10 : E + 40#64 ≠ 2195512#64)
    (n11 : E + 32#64 ≠ 2195520#64) (n12 : E + 40#64 ≠ 2195520#64) :
    (mdL2End s).pc = s.pc + 176#64 ∧
    (∀ a, (mdL2End s).getMem a =
      if a = 2195528#64 then m4hi (s.getReg .x4) (s.getMem (E + 32#64)) (s.getMem (E + 40#64))
      else if a = 2195520#64 then m4lo (s.getReg .x4) (s.getMem (E + 16#64)) (s.getMem (E + 24#64))
      else if a = 2195512#64 then m4hi (s.getReg .x7) (s.getMem (B + 32#64)) (s.getMem (B + 40#64))
      else if a = 2195504#64 then m4lo (s.getReg .x7) (s.getMem (B + 16#64)) (s.getMem (B + 24#64))
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → (mdL2End s).getReg reg = s.getReg reg) := by
  simp only [mdL2End, mdL2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, r28, r26, r10, sx16, sx24, sx32, sx40, sx48, sx56, sx64, sx72,
    n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
  refine ⟨by bv_omega, fun a => rfl, ?_⟩
  · intro reg h1 h11 h12
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h1, h11, h12, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem mdBEnd_fields (s : State) (r10 : s.getReg .x10 = 2195456#64) (r9 : s.getReg .x9 = workSlot 282)
    (r13 : s.getReg .x13 = workSlot 274) (r14 : s.getReg .x14 = workSlot 273) :
    (mdBEnd s).pc = s.pc + 124#64 ∧
    (mdBEnd s).getReg .x5 = mval (s.getReg .x5) (s.getMem 2170896#64) (s.getMem 2170904#64) ∧
    (∀ a, (mdBEnd s).getMem a =
      if a = 2195568#64 then
        (s.getMem 2203640#64 + (s.getMem 2203632#64 - 2166784#64 + 0xFFFFFFFFFFFFFFF0#64) <<< (2 : BitVec 6).toNat)
          ^^^ 63#64
      else if a = 2195560#64 then
        s.getMem 2203640#64 + (s.getMem 2203632#64 - 2166784#64 + 0xFFFFFFFFFFFFFFF0#64) <<< (2 : BitVec 6).toNat
      else if a = 2195576#64 then s.getMem 2203608#64
      else if a = 2195552#64 then dval (s.getReg .x8) (s.getMem 2166800#64) (s.getMem 2166808#64)
      else if a = 2195496#64 then 0#64
      else if a = 2195488#64 then mval (s.getReg .x5) (s.getMem 2170896#64) (s.getMem 2170904#64)
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → (mdBEnd s).getReg reg = s.getReg reg) := by
  simp only [mdBEnd, mdBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, BitVec.reduceEq, r10, r9, r13, r14, W282, W273, W274,
    sxm8, sxm16, sxm40, sx16, sx24, sx32, sx40, sx63, sx96, sx104, sx112, sx120]
  refine ⟨by bv_omega, rfl, fun a => rfl, ?_⟩
  · intro reg h1 h5 h8 h11 h12
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h1, h5, h8, h11, h12, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem mdSEnd_fields (s : State) (r10 : s.getReg .x10 = 2195456#64) :
    (mdSEnd s).pc = s.pc + 56#64 ∧
    (mdSEnd s).getReg .x7 = s.getMem (s.getReg .x25) ^^^ s.getMem (s.getReg .x27) ∧
    (mdSEnd s).getReg .x8 = s.getMem (s.getReg .x13) ^^^ s.getMem (s.getReg .x28) ∧
    (mdSEnd s).getReg .x9 = s.getReg .x28 ∧
    (mdSEnd s).getReg .x15 = workSlot 280 ∧
    (∀ a, (mdSEnd s).getMem a =
      if a = 2195592#64 then s.getMem (s.getReg .x28) ^^^ s.getMem (s.getReg .x26)
      else if a = 2195584#64 then s.getMem (s.getReg .x13) ^^^ s.getMem (s.getReg .x27) ^^^ 1#64
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x15 →
      (mdSEnd s).getReg reg = s.getReg reg) := by
  simp only [mdSEnd, mdSInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, reg_zero, BitVec.reduceAdd, r10, sx0, sx1, sx128, sx136, BitVec.add_zero, luiv]
  refine ⟨by bv_omega, by first | trivial | rfl, by first | trivial | rfl,
    by first | trivial | rw [ExactDiv.ext0, BitVec.add_zero], by decide, fun a => by first | trivial | rfl, ?_⟩
  intro reg h3 h4 h5 h6 h7 h8 h9 h15
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h4, h5, h6, h7, h8, h9, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem mdEEnd_fields (s : State) (r10 : s.getReg .x10 = 2195456#64) :
    (mdEEnd s).pc = s.pc + 20#64 ∧
    (mdEEnd s).getReg .x7 = s.getMem 2195584#64 ∧
    (mdEEnd s).getReg .x8 = s.getMem 2195592#64 ∧
    (mdEEnd s).getReg .x10 = 2195472#64 ∧
    (mdEEnd s).getReg .x9 = s.getReg .x27 ∧
    (mdEEnd s).getReg .x15 = workSlot 280 ∧
    (∀ a, (mdEEnd s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x15 →
      (mdEEnd s).getReg reg = s.getReg reg) := by
  simp only [mdEEnd, mdEInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, reg_zero, r10, sx128, sx136, sx16,
    BitVec.reduceAdd, luiv]
  refine ⟨by bv_omega, by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rfl,
    by first | trivial | rw [ExactDiv.ext0, BitVec.add_zero], by decide, fun _ => by first | trivial | rfl, ?_⟩
  intro reg h7 h8 h9 h10 h15
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h7, h8, h9, h10, h15, ↓reduceIte]

end HermiteSVP.RiscvCandidate.Fz
