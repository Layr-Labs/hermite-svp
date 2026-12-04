import RiscvCandidate.ProgramAddSubZero

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramNormalize ProgramAddSubFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def BodyResult (start finish : State) (value : Int) (maximumLength : Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x10) outSign outDigits ∧
    signedLimbValue outSign outDigits = value ∧ outDigits.length ≤ maximumLength + 1) ∧
  finish.pc = BitVec.ofNat 64 (4096 + 4 * 688) ∧
  finish.getReg .x2 = start.getReg .x2 ∧
  (∀ address, OutsideSlot address (start.getReg .x10) →
    finish.getMem address = start.getMem address)

theorem run_body (state : State) (leftSign rightSign subtract : Bool) (left right : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 608))
    (flip : state.getReg .x13 = signWord subtract)
    (leftStored : Stores state (state.getReg .x11) leftSign left)
    (rightStored : Stores state (state.getReg .x12) rightSign right)
    (leftSafe : SlotSafe (state.getReg .x11))
    (rightSafe : SlotSafe (state.getReg .x12))
    (destSafe : SlotSafe (state.getReg .x10))
    (leftDisjoint : SlotsDisjoint (state.getReg .x11) (state.getReg .x10))
    (rightDisjoint : SlotsDisjoint (state.getReg .x12) (state.getReg .x10))
    (leftBound : left.length < 256) (rightBound : right.length < 256) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 37 * max left.length right.length + 57 ∧
      BodyResult state finish (signedResultValue subtract leftSign rightSign left right)
        (max left.length right.length) := by
  let mode := chooseMode leftSign rightSign subtract (limbValue left) (limbValue right)
  obtain ⟨selected, dispatchSteps, dispatchRun, dispatchBudget, memory, registers, destination,
      leftPointer, rightPointer, sign, selectedPC⟩ :=
    run_dispatch state leftSign rightSign subtract left right pc flip
      leftStored rightStored leftSafe rightSafe
  have selectedSP : selected.getReg .x2 = state.getReg .x2 :=
    registers .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have selectedSlot : SlotSafe (selected.getReg .x16) := by rw [destination]; exact destSafe
  by_cases zero : mode = .zero
  · have zeroPC : selected.pc = BitVec.ofNat 64 (4096 + 4 * 686) := by
      simpa only [show chooseMode leftSign rightSign subtract (limbValue left)
        (limbValue right) = .zero from zero, modeIndex] using selectedPC
    obtain ⟨finish, run, stored, finishPC, sp, mem⟩ :=
      run_zeroSelected selected zeroPC selectedSlot
    refine ⟨finish, dispatchSteps + 5, dispatchRun.thenDo run, by omega,
      ?_, finishPC, sp.trans selectedSP, ?_⟩
    · refine ⟨false, [], ?_, ?_, by simp⟩
      · rwa [destination] at stored
      · rw [chosen_zero leftSign rightSign subtract left right zero]
        rfl
    · intro address outside
      rw [mem address (by rwa [destination]), memory]
  · have leftSource : SlotSafe (selected.getReg .x17) := by
      rw [leftPointer]
      split <;> assumption
    have rightSource : SlotSafe (selected.getReg .x18) := by
      rw [rightPointer]
      split <;> assumption
    have leftSeparate : SlotsDisjoint (selected.getReg .x17) (selected.getReg .x16) := by
      rw [leftPointer, destination]
      split <;> assumption
    have rightSeparate : SlotsDisjoint (selected.getReg .x18) (selected.getReg .x16) := by
      rw [rightPointer, destination]
      split <;> assumption
    let ls := if mode = .subtractRight then rightSign else leftSign
    let rs := if mode = .subtractRight then leftSign else rightSign
    have first : Stores selected (selected.getReg .x17) ls (chosenLeft mode left right) := by
      rw [leftPointer]
      dsimp only [ls, chosenLeft]
      split <;> rename_i h
      · exact stores_mem_eq state selected _ rightSign right rightStored memory
      · exact stores_mem_eq state selected _ leftSign left leftStored memory
    have second : Stores selected (selected.getReg .x18) rs (chosenRight mode left right) := by
      rw [rightPointer]
      dsimp only [rs, chosenRight]
      split <;> rename_i h
      · exact stores_mem_eq state selected _ leftSign left leftStored memory
      · exact stores_mem_eq state selected _ rightSign right rightStored memory
    have arithmeticPC : selected.pc =
        BitVec.ofNat 64 (4096 + 4 * (if modeAdd mode then 648 else 622)) := by
      change selected.pc = BitVec.ofNat 64 (4096 + 4 * modeIndex mode) at selectedPC
      rw [selectedPC]
      have index (m : Mode) (nonzero : m ≠ .zero) :
          modeIndex m = if modeAdd m then 648 else 622 := by
        cases m <;> simp_all [modeIndex, modeAdd]
      rw [index mode zero]
    have firstBound : (chosenLeft mode left right).length < 256 := by
      unfold chosenLeft
      split <;> assumption
    have secondBound : (chosenRight mode left right).length < 256 := by
      unfold chosenRight
      split <;> assumption
    obtain ⟨finish, steps, run, budget, result⟩ :=
      run_selected (modeAdd mode) selected (chosenSign mode leftSign rightSign subtract)
        ls rs (chosenLeft mode left right) (chosenRight mode left right)
        arithmeticPC sign first second leftSource rightSource selectedSlot
        leftSeparate rightSeparate firstBound secondBound
        (chosen_ordered leftSign rightSign subtract left right)
    rw [chosen_max] at budget
    refine ⟨finish, dispatchSteps + steps, dispatchRun.thenDo run, by omega,
      ?_, result.2.1, ?_, ?_⟩
    · obtain ⟨outSign, outDigits, stored, value, length⟩ := result.1
      refine ⟨outSign, outDigits, ?_, value.trans (chosen_value leftSign rightSign subtract left right),
        by simpa only [chosen_max] using length⟩
      rwa [destination] at stored
    · exact (result.2.2.1 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans selectedSP
    · intro address outside
      rw [result.2.2.2 address (by rwa [destination]), memory]

end HermiteSVP.RiscvCandidate.ProgramAddSub
