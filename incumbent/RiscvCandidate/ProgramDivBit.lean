import RiscvCandidate.ProgramDivScan
import RiscvCandidate.DivisionBits

/-! The selected machine bit is the corresponding bit of the stored numerator. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def scanRegisterValue (state : State) (i : Nat) (reg : Reg) : Word :=
  match i with
  | 1 => if reg = .x20 then state.getReg .x20 + signExtend12 (-1) else state.getReg reg
  | 2 => if reg = .x5 then state.getReg .x20 >>> 5 else state.getReg reg
  | 3 => if reg = .x5 then state.getReg .x5 <<< 3 else state.getReg reg
  | 4 => if reg = .x5 then state.getReg .x17 + state.getReg .x5 else state.getReg reg
  | 5 => if reg = .x5 then state.getMem (state.getReg .x5 + 16) else state.getReg reg
  | 6 => if reg = .x6 then state.getReg .x20 &&& 31 else state.getReg reg
  | 7 => if reg = .x11 then state.getReg .x5 >>> ((state.getReg .x6).toNat % 64)
      else state.getReg reg
  | 8 => if reg = .x11 then state.getReg .x11 &&& 1 else state.getReg reg
  | 9 => if reg = .x10 then remainderAddress else state.getReg reg
  | 10 => if reg = .x1 then state.pc + 4 else state.getReg reg
  | _ => state.getReg reg

private theorem scanStep_register (state : State) (i : Fin 11) (reg : Reg) :
    (execInstrBr state (scanInstructions[i.val]'(by simp [scanInstructions]))).getReg reg =
      scanRegisterValue state i.val reg := by
  fin_cases i
  · simp only [scanInstructions, List.getElem_cons_zero, execInstrBr]
    split <;> rfl
  all_goals cases reg <;> rfl

theorem scanState_register_next (state : State) (i : Fin 11) (reg : Reg) :
    (scanState state (i.val + 1)).getReg reg =
      scanRegisterValue (scanState state i.val) i.val reg := by
  rw [scanState_next]
  exact scanStep_register _ i reg

theorem scanEnd_bit (state : State) :
    (scanEnd state).getReg .x11 = selectedBit state := by
  have mask (word : Word) : (word &&& 31).toNat % 64 = (word &&& 31).toNat := by
    rw [Nat.mod_eq_of_lt]
    have bound := Nat.and_le_right (n := word.toNat) (m := 31)
    change word.toNat &&& 31 < 64
    omega
  have digitIndex : (scanState state 3).getReg .x5 = bitIndex state >>> 5 := by
    rw [scanState_register_next state ⟨2, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte]
    rw [scanState_counter state 2 (by decide)]
  have digitOffset : (scanState state 4).getReg .x5 = (bitIndex state >>> 5) <<< 3 := by
    rw [scanState_register_next state ⟨3, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte, digitIndex]
  have pointer : (scanState state 5).getReg .x5 =
      state.getReg .x17 + ((bitIndex state >>> 5) <<< 3) := by
    rw [scanState_register_next state ⟨4, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte, digitOffset]
    rw [scanState_register_frame state 4 .x17 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  have digit : (scanState state 6).getReg .x5 = state.getMem (bitAddress state) := by
    rw [scanState_register_next state ⟨5, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte, pointer]
    change (scanState state 5).mem (bitAddress state) = state.mem (bitAddress state)
    rw [scanState_memory]
  have digit' : (scanState state 7).getReg .x5 = state.getMem (bitAddress state) := by
    rw [scanState_register_next state ⟨6, by decide⟩]
    simpa only [scanRegisterValue, reduceCtorEq, ↓reduceIte] using digit
  have shift : (scanState state 7).getReg .x6 = bitIndex state &&& 31 := by
    rw [scanState_register_next state ⟨6, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte]
    rw [scanState_counter state 6 (by decide)]
  have shifted : (scanState state 8).getReg .x11 =
      state.getMem (bitAddress state) >>> (bitIndex state &&& 31).toNat := by
    rw [scanState_register_next state ⟨7, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte, digit', shift, mask]
  have bit : (scanState state 9).getReg .x11 = selectedBit state := by
    rw [scanState_register_next state ⟨8, by decide⟩]
    simp only [scanRegisterValue, ↓reduceIte, shifted, selectedBit]
  have bit' : (scanState state 10).getReg .x11 = selectedBit state := by
    rw [scanState_register_next state ⟨9, by decide⟩]
    simpa only [scanRegisterValue, reduceCtorEq, ↓reduceIte] using bit
  rw [scanEnd, scanState_register_next state ⟨10, by decide⟩]
  simpa only [scanRegisterValue, reduceCtorEq, ↓reduceIte] using bit'

end HermiteSVP.RiscvCandidate.ProgramDiv
