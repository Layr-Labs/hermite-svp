import RiscvCandidate.ProgramDivInplaceLoop
import RiscvCandidate.ProgramDivInplaceCut
import RiscvCandidate.ProgramDivInplaceModel

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv
open Inplace

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

theorem subtract_inputs (state : State) (remainder divisor : List Nat)
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor) :
    let ready := blockEnd .subtract state
    leftCount ready = BitVec.ofNat 64 remainder.length ∧
    rightCount ready = BitVec.ofNat 64 divisor.length ∧
    ready.getReg .x13 = state.getReg .x10 ∧ ready.getReg .x5 = state.getReg .x5 := by
  have args := subtract_fields state
  refine ⟨?_,?_,args.1,blockEnd_registers .subtract state _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)⟩
  · rw [leftCount,args.2.1,blockEnd_memory]
    exact remainderStored.2.1
  · rw [rightCount,args.2.2.1,blockEnd_memory]
    exact divisorStored.2.1

/-- A restoring subtraction updates the low limbs selected by the comparison.
Their radix modulus exceeds the exact restored remainder. -/
theorem run_subtractCall (state : State) (remainder divisor : List Nat) (kind : WidthCase) (cut : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 884))
    (remainderStored : Stores state remainderAddress false remainder)
    (divisorStored : Stores state (state.getReg .x18) false divisor)
    (ordered : limbValue divisor ≤ limbValue remainder)
    (small : limbValue remainder - limbValue divisor < limbBase^cut)
    (cutLeft : cut ≤ remainder.length) (cutRight : cut ≤ divisor.length)
    (choice : Choice (blockEnd .subtract state) kind)
    (width : widthWord (blockEnd .subtract state) kind = BitVec.ofNat 64 cut)
    (remainderSafe : SlotSafe remainderAddress)
    (divisorSafe : SlotSafe (state.getReg .x18))
    (divisorRemainder : SlotsDisjoint (state.getReg .x18) remainderAddress) :
    ∃ finish steps output, Runs Program.image state finish steps steps ∧
      steps ≤ 20 * cut + 31 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 892) ∧
      Stores finish remainderAddress false output ∧
      limbValue output = limbValue remainder - limbValue divisor ∧
      output.length ≤ remainder.length ∧ finish.getReg .x21 = 1 ∧
      Preserved state finish ∧
      (∀ address, OutsideSlot address remainderAddress →
        finish.getMem address = state.getMem address) := by
  let ready := blockEnd .subtract state
  let chosen := chooseEnd ready kind
  let head := headerEnd chosen
  let low := remainder.take cut
  let lowDivisor := divisor.take cut
  let rawDigits := (subLimbs low lowDivisor 0).1
  have divisorCap : divisor.length ≤ 256 := divisorStored.2.2.1
  have cutCap := cutRight.trans divisorCap
  have lowLength : low.length = cut := by simp [low,Nat.min_eq_left cutLeft]
  have lowDivisorLength : lowDivisor.length = cut := by simp [lowDivisor,Nat.min_eq_left cutRight]
  have lowValid : ValidLimbs low := fun d m => remainderStored.2.2.2.1 d (List.mem_of_mem_take m)
  have divisorValid : ValidLimbs lowDivisor := fun d m => divisorStored.2.2.2.1 d (List.mem_of_mem_take m)
  obtain ⟨rawValid,rawLength,rawValue⟩ := low_subtraction_at remainder divisor cut cutLeft cutRight
    remainderStored.2.2.2.1 divisorStored.2.2.2.1 ordered small
  change ValidLimbs rawDigits at rawValid
  change rawDigits.length = cut at rawLength
  change limbValue rawDigits = _ at rawValue
  have args := subtract_fields state
  have readyPC := blockEnd_pc .subtract state pc
  obtain ⟨choiceSteps,chooseRun,chooseBudget⟩ := run_choose_bounded ready kind readyPC choice
    (by rw [args.2.1]; exact remainderSafe) (by rw [args.2.2.1]; exact divisorSafe)
  have selected := choose_fields ready kind readyPC choice
  have chosenR : chosen.getReg .x11 = remainderAddress :=
    (selected.registers _ (by decide) (by decide)).trans args.2.1
  have chosenD : chosen.getReg .x12 = state.getReg .x18 :=
    (selected.registers _ (by decide) (by decide)).trans args.2.2.1
  have chosenPreserved : Preserved ready chosen := by
    intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact selected.registers _ (by decide) (by decide)
  have headRun := run_header chosen selected.pc (by rw [chosenR]; exact remainderSafe)
  have fields := header_fields chosen cut selected.pc (selected.width.trans width) cutCap
  have dest : head.getReg .x10 = remainderAddress := fields.2.2.1.trans chosenR
  have headMem (address : Word) : head.getMem address =
      if address = remainderAddress + 8 then BitVec.ofNat 64 cut else state.getMem address := by
    rw [fields.2.2.2.2.2.2.2,chosenR,selected.memory,blockEnd_memory]
  have cross (i : Nat) (hi : i < 256) :
      limbAddress (state.getReg .x18) i ≠ remainderAddress + 8 :=
    wordAddress_separate divisorSafe remainderSafe divisorRemainder (16 + 8*i) 8
      (by change 16+8*i < 4096; omega) (by decide)
  have position : Position head remainderAddress (state.getReg .x18) 0 low lowDivisor 0 := by
    refine ⟨by simpa [loopIndex,lowLength] using fields.1, ?_, ?_, ?_, fields.2.2.2.2.2.1, ?_, ?_⟩
    · rw [lowLength]; exact fields.2.1
    · simpa [wordAddress] using fields.2.2.2.1.trans chosenR
    · simpa [wordAddress] using fields.2.2.2.2.1.trans chosenD
    · intro i
      have inCut : i.val < cut := i.isLt.trans_le lowLength.le
      have inside : i.val < remainder.length := inCut.trans_le cutLeft
      have smallIndex : i.val < 256 := inCut.trans_le cutCap
      have headerDistinct : limbAddress remainderAddress i.val ≠ remainderAddress + (8 : Word) :=
        (ProgramNormalize.limb_ne_headers remainderSafe i.val smallIndex).2
      rw [Nat.zero_add, headMem, if_neg headerDistinct]
      rw [remainderStored.2.2.2.2.2.2 ⟨i.val,inside⟩]
      simp only [low,List.getElem_take]
    · intro i
      have inside : i.val < divisor.length := (i.isLt.trans_le lowDivisorLength.le).trans_le cutRight
      rw [Nat.zero_add,headMem,if_neg (cross i.val (inside.trans_le divisorCap))]
      rw [divisorStored.2.2.2.2.2.2 ⟨i.val,inside⟩]
      simp only [lowDivisor,List.getElem_take]
  obtain ⟨worked,loopRun,loopResult⟩ := run_loop head remainderAddress (state.getReg .x18)
    0 low lowDivisor 0 (lowLength.trans lowDivisorLength.symm) (by simpa only [Nat.zero_add,lowLength] using cutCap)
    remainderSafe divisorSafe divisorRemainder.symm lowValid divisorValid
    (by decide) position
  have workedSlot := loopResult.resultSlot.trans dest
  have raw : ProgramNormalize.RawStores worked remainderAddress false rawDigits := by
    refine ⟨?_,?_,rawLength.le.trans cutCap,rawValid,?_⟩
    · rw [loopResult.frame _ ?_, headMem, if_neg ?_]
      · exact remainderStored.1
      · exact ((wordAddress_injective remainderSafe 0 8 (by decide) (by decide)).not.mpr (by decide))
      · intro j hj
        simpa only [Nat.zero_add] using (ProgramNormalize.limb_ne_headers remainderSafe j (by omega)).1.symm
    · rw [loopResult.frame _ ?_,headMem,if_pos rfl,rawLength]
      intro j hj
      rw [Nat.zero_add]
      exact (ProgramNormalize.limb_ne_headers remainderSafe j (by omega)).2.symm
    · intro i
      simpa only [Nat.zero_add] using loopResult.stored i
  have call := normalizeCall_fields worked loopResult.pc
  have callSlot : (normalizeCallEnd worked).getReg .x10 = remainderAddress :=
    (call.2.2.1 _ (by decide)).trans workedSlot
  have callRaw : ProgramNormalize.RawStores (normalizeCallEnd worked)
      ((normalizeCallEnd worked).getReg .x10) false rawDigits := by
    rw [callSlot]
    refine ⟨?_,?_,raw.2.2.1,rawValid,?_⟩
    · rw [call.2.2.2]; exact raw.1
    · rw [call.2.2.2]; exact raw.2.1
    · intro i; rw [call.2.2.2]; exact raw.2.2.2.2 i
  obtain ⟨normalized,normSteps,normRun,normCost,normResult⟩ :=
    ProgramNormalize.run_normalize (normalizeCallEnd worked) false rawDigits call.1 callRaw
      (by rw [callSlot]; exact remainderSafe)
  have returnPC : normalized.pc = BitVec.ofNat 64 (4096+4*971) := by
    rw [normResult.2.2.2,call.2.1]
    decide
  obtain ⟨negative,output,outStored,outValue,outLength⟩ := normResult.1
  have nonneg : 0 ≤ signedLimbValue negative output := by rw [outValue]; simp [signedLimbValue]
  have sign := stored_nonnegative_sign normalized _ negative output outStored nonneg
  subst negative
  have resultValue : limbValue output = limbValue remainder - limbValue divisor := by
    simpa [signedLimbValue,rawValue] using outValue
  let final := jumpBitEnd normalized
  have jump := jumpBit_fields normalized returnPC
  have finalNorm (address : Word) : final.getMem address = normalized.getMem address := jump.2.2 address
  have finalStable : Preserved worked final := by
    intro reg member
    rw [jump.2.1, normResult.2.1, call.2.2.1]
    all_goals
      intro equal
      simp_all
  have combined := ((((run_block .subtract state pc).thenDo chooseRun).thenDo headRun).thenDo loopRun).thenDo
    ((run_normalizeCall worked loopResult.pc).thenDo normRun)
  refine ⟨blockEnd .one final, 4+choiceSteps+8+12*low.length+(1+normSteps)+1+1, output,
    (combined.thenDo (run_jumpBit normalized returnPC)).thenDo (run_block .one final jump.1),
    by rw [lowLength]; rw [rawLength] at normCost; omega, blockEnd_pc .one final jump.1,
    ?_,resultValue,by omega,one_bit final,?_,?_⟩
  · rw [← callSlot]
    exact ProgramAddSubFrame.stores_mem_eq normalized (blockEnd .one final) _ false output outStored
      (fun address => (blockEnd_memory .one final address).trans (finalNorm address))
  · have initialStable := ((preserved_block .subtract state).trans chosenPreserved).trans fields.2.2.2.2.2.2.1
    exact ((initialStable.trans loopResult.registers).trans finalStable).trans (preserved_block .one final)
  · intro address outside
    have outsideHead : address ≠ remainderAddress := by
      simpa [wordAddress] using outside 0 (by decide)
    have outsideCount : address ≠ remainderAddress + (8 : Word) := outside 8 (by decide)
    have outsideDigits (j : Nat) (hj : j < low.length) :
        address ≠ limbAddress remainderAddress (0+j) := by
      rw [Nat.zero_add]
      exact outside (16+8*j) (by omega)
    rw [blockEnd_memory,finalNorm,normResult.2.2.1 address
      (by rw [callSlot]; exact outsideHead) (by rw [callSlot]; exact outsideCount),
      call.2.2.2,loopResult.frame address outsideDigits,headMem,if_neg outsideCount]

end HermiteSVP.RiscvCandidate.ProgramDivBody
