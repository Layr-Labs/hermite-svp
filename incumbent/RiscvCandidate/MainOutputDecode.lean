import RiscvCandidate.MainOutputBlocks

namespace HermiteSVP.RiscvCandidate.MainOutput

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def decodeInstructions (empty negative : Bool) : List Instr :=
  [.LD .x6 .x5 8, .ADDI .x7 .x0 1, .BLTU .x7 .x6 60,
   .ADDI .x6 .x0 0, .LD .x7 .x5 8, .BEQ .x7 .x0 20] ++
  (if empty then [] else [.LD .x6 .x5 16, .LD .x7 .x5 0, .BEQ .x7 .x0 8] ++
    if negative then [.SUB .x6 .x0 .x6] else [])
def decodePositions (empty negative : Bool) : List Nat :=
  [497,498,499,500,501,502] ++
  (if empty then [] else [503,504,505] ++ if negative then [506] else [])
def decodeEnd (state : State) (empty negative : Bool) : State :=
  (decodeInstructions empty negative).foldl execInstrBr state

theorem run_decode (state : State) (empty negative : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 497))
    (length : state.getMem (state.getReg .x5 + 8#64) = if empty then 0#64 else 1#64)
    (sign : state.getMem (state.getReg .x5) = if negative then 1#64 else 0#64)
    (safe : SlotSafe (state.getReg .x5)) :
    Runs Program.image state (decodeEnd state empty negative)
      (decodeInstructions empty negative).length (decodeInstructions empty negative).length := by
  have access0 : accessValid (state.getReg .x5) 8 = true := by
    simpa [wordAddress] using slotWord_access safe 0 (by decide)
  have access8 : accessValid (state.getReg .x5 + 8#64) 8 = true :=
    slotWord_access safe 1 (by decide)
  have access16 : accessValid (state.getReg .x5 + 16#64) 8 = true :=
    slotLimb_access safe 0 (by decide)
  apply run_path (decodeInstructions empty negative) (decodePositions empty negative) state
    (by cases empty <;> cases negative <;> rfl)
  · intro i; cases empty <;> cases negative <;> fin_cases i <;> rfl
  · intro i; cases empty <;> cases negative <;> fin_cases i <;>
      simp [decodeInstructions, decodePositions, execInstrBr, reg_pc, reg_set, pc_set,
        mem_pc, MachineState.getMem_setReg, reg_zero, pc, length, sign, signExtend12]
  · intro i; cases empty <;> cases negative <;> fin_cases i <;> simp [decodePositions]
  · intro i
    cases empty <;> cases negative <;> fin_cases i <;>
      simp [decodeInstructions, ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
        reg_pc, reg_set, pc_set, mem_pc, MachineState.getMem_setReg, reg_zero, length, sign,
        access0, access8, access16, signExtend12]
  · intro i; cases empty <;> cases negative <;> fin_cases i <;> rfl

theorem decodeEnd_fields (state : State) (empty negative : Bool) (magnitude : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 497))
    (length : state.getMem (state.getReg .x5 + 8#64) = if empty then 0#64 else 1#64)
    (sign : state.getMem (state.getReg .x5) = if negative then 1#64 else 0#64)
    (digit : empty = false → state.getMem (state.getReg .x5 + 16#64) = BitVec.ofNat 64 magnitude)
    (zero : empty = true → magnitude = 0) :
    (decodeEnd state empty negative).pc = BitVec.ofNat 64 (4096 + 4 * 507) ∧
    (decodeEnd state empty negative).getReg .x6 =
      BitVec.ofInt 64 (if negative then -(magnitude : Int) else (magnitude : Int)) ∧
    (∀ address, (decodeEnd state empty negative).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 →
      (decodeEnd state empty negative).getReg reg = state.getReg reg) := by
  cases empty <;> cases negative <;>
    simp [decodeEnd, decodeInstructions, execInstrBr, reg_pc, reg_set, pc_set, mem_pc,
      MachineState.getMem_setReg, reg_zero, pc, length, sign, digit, zero, signExtend12,
      signExtend13, BitVec.ofInt_neg] <;>
    intro reg h6 h7 <;> cases reg <;> simp_all [reg_zero]

/-- A canonical coordinate of magnitude at most 2^24 occupies at most one
32-bit limb, so the program's output guard always succeeds. -/
theorem decode_stored (state : State) (value : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 497))
    (stored : StoresInt state (state.getReg .x5) value)
    (bounded : value.natAbs ≤ 2^24)
    (safe : SlotSafe (state.getReg .x5)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 10 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 507) ∧
      finish.getReg .x6 = BitVec.ofInt 64 value ∧
      (∀ address, finish.getMem address = state.getMem address) ∧
      (∀ reg, reg ≠ .x6 → reg ≠ .x7 → finish.getReg reg = state.getReg reg) := by
  obtain ⟨negative,digits,stored,valueEq,bound⟩ := stored.length_bound 24 bounded
  have bound : digits.length ≤ 1 := by simpa using bound
  cases digits with
  | nil =>
    have length : state.getMem (state.getReg .x5 + 8#64) = 0#64 := stored.2.1
    have value : value = 0 := by simpa [signedLimbValue, limbValue] using valueEq.symm
    have sign : negative = false := stored.2.2.2.2.1 rfl
    subst negative
    have fields := decodeEnd_fields state true false 0 pc length stored.1
      (by simp) (by simp)
    refine ⟨decodeEnd state true false, 6, run_decode state true false pc length stored.1 safe,
      by decide, fields.1, ?_, fields.2.2.1, fields.2.2.2⟩
    simpa [value] using fields.2.1
  | cons digit tail =>
    have tailEmpty : tail = [] := by simpa using bound
    subst tail
    have length : state.getMem (state.getReg .x5 + 8#64) = 1#64 := stored.2.1
    have first : state.getMem (state.getReg .x5 + 16#64) = BitVec.ofNat 64 digit :=
      stored.2.2.2.2.2.2 ⟨0,by simp⟩
    have fields := decodeEnd_fields state false negative digit pc length stored.1
      (fun _ => first) (by simp)
    have value : (if negative then -(digit : Int) else (digit : Int)) = value := by
      simpa [signedLimbValue, limbValue] using valueEq
    refine ⟨decodeEnd state false negative, (decodeInstructions false negative).length,
      run_decode state false negative pc length stored.1 safe, ?_, fields.1, ?_,
      fields.2.2.1, fields.2.2.2⟩
    · cases negative <;> decide
    · simpa [value] using fields.2.1

end HermiteSVP.RiscvCandidate.MainOutput
