import RiscvCandidate.ProgramLeafShiftFrame
import RiscvCandidate.ProgramShiftStored

/-! The division calls use a leaf shift that writes only its integer slot. -/
namespace HermiteSVP.RiscvCandidate.LeafShift

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory
open ProgramDivSeed (wordZero)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure ShiftResult (start finish : State) (digits : List Nat) : Prop where
  pc : finish.pc = start.getReg .x1 &&& ~~~(1 : Word)
  stored : Stores finish (start.getReg .x10) false (shiftedDigits digits (start.getReg .x11).toNat)
  stable : Stable start finish
  memory : ∀ address, (∀ offset < 4096, address ≠ wordAddress (start.getReg .x10) offset) →
    finish.getMem address = start.getMem address

theorem run_shift (state : State) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*972))
    (stored : Stores state (state.getReg .x10) false digits)
    (small : (state.getReg .x11).toNat < 2)
    (capacity : digits.length < 256) (slot : SlotSafe (state.getReg .x10)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps + 3*digits.length ≤ 9*digits.length+9 +
        3*(shiftedDigits digits (state.getReg .x11).toNat).length ∧ ShiftResult state finish digits := by
  let base := state.getReg .x10
  let carry := (state.getReg .x11).toNat
  let first := entryEnd state
  let model := shiftLimbs digits carry
  have valid := stored.2.2.2.1
  have modelSpec := shiftLimbs_correct digits carry valid small
  have firstFields := entry_fields state digits.length pc stored.2.1 (by omega)
  have firstPos : Position first base 0 digits carry := by
    refine ⟨firstFields.pc,firstFields.counter,?_,?_,firstFields.mask,?_⟩
    · simpa [wordAddress,base] using firstFields.pointer
    · rw [firstFields.carry]
      simp [carry,BitVec.ofNat_toNat]
    · intro i
      rw [Nat.zero_add,firstFields.memory]
      exact stored.2.2.2.2.2.2 i
  obtain ⟨ready,loopRun,loop⟩ := run_loop first base 0 digits carry (by omega) slot valid small firstPos
  have stable := firstFields.stable.trans loop.stable
  have baseReg : ready.getReg .x10 = base := stable .x10 (by simp)
  have pointer : ready.getReg .x7 = wordAddress base (8*digits.length) := by
    simpa only [Nat.zero_add] using loop.pointer
  have nextAddress : ready.getReg .x7 + 16 = limbAddress base digits.length := by
    rw [pointer]
    unfold wordAddress limbAddress
    change (base + BitVec.ofNat 64 (8*digits.length)) + BitVec.ofNat 64 16 = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm (8*digits.length) 16]
  have digitSafe : accessValid (ready.getReg .x7+16) 8 = true := by
    rw [nextAddress]
    exact slotLimb_access slot digits.length capacity
  have headerSafe : accessValid (ready.getReg .x10+8) 8 = true := by
    rw [baseReg]
    exact slotWord_access slot 1 (by decide)
  let final := footerEnd ready
  have footRun := run_footer ready loop.pc digitSafe headerSafe
  have footFields := footer_fields ready
  have tailZero : ready.getReg .x6 = 0#64 ↔ model.2 = 0 := by
    rw [loop.carryWord]
    exact wordZero (by have bound := modelSpec.2.2.1; omega)
  have lengthReg : ready.getReg .x9 + 1 = BitVec.ofNat 64 (digits.length+1) := by
    rw [loop.lengthReg,firstFields.lengthReg,BitVec.ofNat_add]
    rfl
  have finalMemory (address : Word) :
      final.getMem address = if model.2=0 then ready.getMem address
        else if address=base+8 then BitVec.ofNat 64 (digits.length+1)
        else if address=limbAddress base digits.length then BitVec.ofNat 64 model.2
        else ready.getMem address := by
    change (footerEnd ready).getMem address = _
    rw [footFields.2.2,baseReg,nextAddress,lengthReg]
    by_cases zero : model.2=0
    · simp [zero,tailZero.mpr zero]
    · have active : ready.getReg .x6≠0#64 := fun equal => zero (tailZero.mp equal)
      rw [if_neg active,if_neg zero,loop.carryWord]
  have readyMemory (address : Word) (outside : ∀ j < digits.length, address ≠ limbAddress base j) :
      ready.getMem address = state.getMem address := by
    rw [loop.memory address (by simpa only [Nat.zero_add] using outside),firstFields.memory]
  have headerApart : base ≠ base+(8:Word) := by
    have different := (wordAddress_injective slot 0 8 (by decide) (by decide)).not.mpr
      (by decide : (0 : Nat) ≠ 8)
    simpa [wordAddress,base] using different
  have lengthFormula := shiftedDigits_length digits carry valid small
  have outLength : (shiftedDigits digits carry).length ≤ digits.length+1 := by
    rw [lengthFormula]
    split <;> omega
  have footerCost : 7+9*digits.length+footerCycles ready+3*digits.length ≤
      9*digits.length+9+3*(shiftedDigits digits carry).length := by
    rw [lengthFormula]
    unfold footerCycles
    by_cases zero : model.2=0
    · simp [tailZero.mpr zero, show (shiftLimbs digits carry).2=0 from zero]
      omega
    · have active : ready.getReg .x6 ≠ 0#64 := fun h => zero (tailZero.mp h)
      simp [active, show (shiftLimbs digits carry).2 ≠ 0 from zero]
      omega
  refine ⟨final,7+9*digits.length+footerCycles ready,
    ((run_entry state pc slot).thenDo loopRun).thenDo footRun,footerCost,?_⟩
  refine ⟨?_,?_,stable.trans footFields.2.1,?_⟩
  · change (footerEnd ready).pc = _
    rw [footFields.1,stable .x1 (by simp)]
  · refine ⟨?_,?_,by change (shiftedDigits digits carry).length≤256; omega,
      shiftedDigits_valid digits carry valid small,fun _ => rfl,
      shiftedDigits_canonical digits carry valid small stored.2.2.2.2.2.1,?_⟩
    · change final.getMem base = 0#64
      have noHigh : base ≠ limbAddress base digits.length :=
        (ProgramNormalize.limb_ne_headers slot _ capacity).1.symm
      have initial (j : Nat) (inside : j < digits.length) : base ≠ limbAddress base j :=
        (ProgramNormalize.limb_ne_headers slot j (by omega)).1.symm
      rw [finalMemory,if_neg headerApart,if_neg noHigh,readyMemory base initial]
      rw [ite_self]
      exact stored.1
    · change final.getMem (base+8) = BitVec.ofNat 64 (shiftedDigits digits carry).length
      have initial (j : Nat) (inside : j < digits.length) : base+(8:Word) ≠ limbAddress base j :=
        (ProgramNormalize.limb_ne_headers slot j (by omega)).2.symm
      rw [finalMemory,if_pos rfl,readyMemory _ initial,stored.2.1,lengthFormula]
      change (if model.2=0 then BitVec.ofNat 64 digits.length else BitVec.ofNat 64 (digits.length+1)) = _
      by_cases zero : model.2=0 <;> simp [zero,model] at *
    · intro i
      change final.getMem (limbAddress base i.val) =
        BitVec.ofNat 64 (shiftedDigits digits carry)[i.val]
      have size := i.isLt
      change i.val < (shiftedDigits digits carry).length at size
      have addressRoom : i.val < 256 := by omega
      have header : limbAddress base i.val ≠ base+(8:Word) :=
        (ProgramNormalize.limb_ne_headers slot i.val addressRoom).2
      by_cases low : i.val < digits.length
      · have rawInside : i.val < model.1.length := by rw [modelSpec.2.1]; exact low
        have raw := loop.stored ⟨i.val,rawInside⟩
        rw [Nat.zero_add] at raw
        have upper : limbAddress base i.val ≠ limbAddress base digits.length :=
          slotLimb_distinct slot _ _ addressRoom capacity (by omega)
        rw [finalMemory,if_neg header,if_neg upper,ite_self,raw,
          ProgramShift.shiftedDigits_get_low digits carry i.val valid small low]
      · have nonzero : model.2 ≠ 0 := by
          intro zero
          have h : (shiftLimbs digits carry).2 = 0 := zero
          simp [lengthFormula,h] at size
          omega
        have index : i.val = digits.length := by
          have lengthHigh : (shiftedDigits digits carry).length = digits.length+1 := by
            rw [lengthFormula,if_neg (show (shiftLimbs digits carry).2≠0 from nonzero)]
          have smaller := size.trans_le lengthHigh.le
          omega
        rw [finalMemory,if_neg nonzero,if_neg header,if_pos (congrArg (limbAddress base) index)]
        have high := ProgramShift.shiftedDigits_get_high digits carry valid small nonzero
        simpa only [model,index] using congrArg (BitVec.ofNat 64) high.symm
  · intro address outside
    have head : address ≠ base+(8:Word) := outside 8 (by decide)
    have extra : address ≠ limbAddress base digits.length := outside _ (by omega)
    have initial (j : Nat) (inside : j < digits.length) :
        address ≠ limbAddress base j := outside _ (by omega)
    rw [finalMemory,if_neg head,if_neg extra,ite_self,readyMemory address initial]

end HermiteSVP.RiscvCandidate.LeafShift
