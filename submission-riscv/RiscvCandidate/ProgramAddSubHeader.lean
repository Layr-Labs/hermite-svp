import RiscvCandidate.ProgramAddSubFinishBlocks
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def headerInstructions (addition : Bool) : List Instr :=
  [.SD .x16 .x19 0, .SD .x16 (headerLength addition) 8, .ADDI .x10 .x16 0,
   .JAL .x1 (if addition then -528 else -376)]

def headerState (addition : Bool) (state : State) (count : Nat) : State :=
  ((headerInstructions addition).take count).foldl execInstrBr state

def headerEnd (addition : Bool) (state : State) : State := headerState addition state 4
def afterNormalizeIndex (addition : Bool) : Nat := if addition then 685 else 647

theorem run_header (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * headerIndex addition))
    (slot : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (headerEnd addition state) 4 4 := by
  have signSafe : accessValid (state.getReg .x16 + 0) 8 = true := by
    simpa [wordAddress] using slotWord_access slot 0 (by decide)
  have lengthSafe : accessValid (state.getReg .x16 + 8) 8 = true :=
    slotWord_access slot 1 (by decide)
  apply ProgramNormalize.run_path (headerInstructions addition)
    [headerIndex addition, headerIndex addition + 1, headerIndex addition + 2,
     headerIndex addition + 3] state (by rfl)
  · intro i
    cases addition <;> fin_cases i <;> rfl
  · intro i
    cases addition <;> fin_cases i <;>
      simp [headerInstructions, headerIndex, execInstrBr, MachineState.setPC, pc,
        MachineState.getReg, MachineState.setReg, MachineState.setMem] <;>
      simp only [BitVec.add_assoc] <;> rfl
  · intro i
    cases addition <;> fin_cases i <;> decide
  · intro i
    fin_cases i
    · change (if accessValid (state.getReg .x16 + 0) 8 then some _ else none) = _
      exact if_pos signSafe
    · change (if accessValid (state.getReg .x16 + 8) 8 then some _ else none) = _
      exact if_pos lengthSafe
    · rfl
    · rfl
  · intro i
    fin_cases i <;> rfl

theorem headerEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (headerEnd addition state).getMem address =
      if address = state.getReg .x16 + 8 then state.getReg (headerLength addition)
      else if address = state.getReg .x16 then state.getReg .x19
      else state.getMem address := by
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.getMem, MachineState.setMem, MachineState.setPC,
    signExtend12]
  split_ifs <;> simp_all

theorem headerEnd_registers (addition : Bool) (state : State) (reg : Reg)
    (h1 : reg ≠ .x1) (h10 : reg ≠ .x10) :
    (headerEnd addition state).getReg reg = state.getReg reg := by
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setMem, MachineState.setPC, h1, h10]

theorem headerEnd_destination (addition : Bool) (state : State) :
    (headerEnd addition state).getReg .x10 = state.getReg .x16 := by
  simp [headerEnd, headerState, headerInstructions, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setMem, MachineState.setPC, signExtend12]

theorem headerEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * headerIndex addition)) :
    (headerEnd addition state).pc = BitVec.ofNat 64 (4096 + 4 * 552) := by
  cases addition <;> simp [headerEnd, headerState, headerInstructions, execInstrBr,
    MachineState.setPC, pc, signExtend21, headerIndex]

theorem headerEnd_return (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * headerIndex addition)) :
    (headerEnd addition state).getReg .x1 =
      BitVec.ofNat 64 (4096 + 4 * afterNormalizeIndex addition) := by
  cases addition <;> simp [headerEnd, headerState, headerInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setMem,
    MachineState.setPC, pc, headerIndex, afterNormalizeIndex]

private theorem header_ne_limb (base : BitVec 64) (safe : SlotSafe base)
    (offset : Nat) (header : offset = 0 ∨ offset = 8)
    (index : Nat) (bounded : index < 256) :
    limbAddress base index ≠ wordAddress base offset := by
  intro equal
  have offsets := (wordAddress_injective safe (16 + 8 * index) offset
    (by change 16 + 8 * index ≤ 4096; omega)
    (by rcases header with rfl | rfl <;> decide)).mp equal
  rcases header with rfl | rfl <;> omega

theorem headerEnd_rawStores (addition : Bool) (state : State) (negative : Bool)
    (digits : List Nat) (slot : SlotSafe (state.getReg .x16))
    (sign : state.getReg .x19 = if negative then 1 else 0)
    (length : state.getReg (headerLength addition) = BitVec.ofNat 64 digits.length)
    (bounded : digits.length ≤ 256) (valid : ValidLimbs digits)
    (stored : DigitsAt state (state.getReg .x16) digits) :
    RawStores (headerEnd addition state) (state.getReg .x16) negative digits := by
  have distinct : state.getReg .x16 ≠ state.getReg .x16 + 8 := by
    have h := wordAddress_injective slot 0 8 (by decide) (by decide)
    simpa [wordAddress] using h.not.mpr (by decide : ¬(0 : Nat) = 8)
  refine ⟨?_, ?_, bounded, valid, ?_⟩
  · rw [headerEnd_memory, if_neg distinct, if_pos rfl, sign]
  · rw [headerEnd_memory, if_pos rfl, length]
  · intro i
    have notSign : limbAddress (state.getReg .x16) i.val ≠ state.getReg .x16 := by
      simpa [wordAddress] using header_ne_limb _ slot 0 (Or.inl rfl) i.val (by omega)
    have notLength : limbAddress (state.getReg .x16) i.val ≠ state.getReg .x16 + 8 :=
      header_ne_limb _ slot 8 (Or.inr rfl) i.val (by omega)
    rw [headerEnd_memory, if_neg notLength, if_neg notSign]
    exact stored i

def afterNormalizeEnd (addition : Bool) (state : State) : State :=
  execInstrBr state (.JAL .x0 (if addition then 12 else 164))

theorem run_afterNormalize (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * afterNormalizeIndex addition)) :
    Runs Program.image state (afterNormalizeEnd addition state) 1 1 := by
  apply Runs.ordinary (instruction := .base (.JAL .x0 (if addition then 12 else 164)))
  · apply fetch_fast Program.image state (afterNormalizeIndex addition)
    · cases addition <;> decide
    · exact pc
    · cases addition <;> rfl
  · rfl

theorem afterNormalizeEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * afterNormalizeIndex addition)) :
    (afterNormalizeEnd addition state).pc = BitVec.ofNat 64 (4096 + 4 * 688) := by
  cases addition <;> simp [afterNormalizeEnd, execInstrBr, MachineState.setPC,
    pc, afterNormalizeIndex, signExtend21]

theorem afterNormalizeEnd_registers (addition : Bool) (state : State) (reg : Reg) :
    (afterNormalizeEnd addition state).getReg reg = state.getReg reg := by
  simp [afterNormalizeEnd, execInstrBr, MachineState.setReg, MachineState.getReg,
    MachineState.setPC]

theorem afterNormalizeEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (afterNormalizeEnd addition state).getMem address = state.getMem address := by
  simp [afterNormalizeEnd, execInstrBr, MachineState.setReg, MachineState.getMem,
    MachineState.setPC]

attribute [irreducible] headerState headerEnd afterNormalizeEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
