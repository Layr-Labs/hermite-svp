import RiscvCandidate.ProgramRadixApplyWindow
import RiscvCandidate.ProgramRadixBuffer
import RiscvCandidate.ProgramRadixWrite

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (LoopLayout LoopPreserved remainderAddress)
open ProgramDivSeed (wordNat)
open QuotientEstimate (RadixInvariant radix_window_step radix_window_done)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def DigitUntouched (addr base : Word) : Prop :=
  ∀ i<256, addr≠limbAddress base i

def LoopStable (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x2,.x10,.x11,.x12,.x13,.x16,.x17,.x18,.x19,.x20,.x23,.x24],
    t.getReg reg=s.getReg reg

theorem LoopStable.trans {s t u : State} (a : LoopStable s t) (b : LoopStable t u) :
    LoopStable s u := fun reg member => (b reg member).trans (a reg member)

theorem LoopStable.preserved {s t : State} (a : LoopStable s t) : LoopPreserved s t := by
  intro reg member
  exact a reg (by fin_cases member <;> decide)

theorem NormalizedDivisor.withRegisters {s t : State} {divisor : List Nat} {shift scale b : Nat}
    (h : NormalizedDivisor s divisor shift scale b) (stable : LoopStable s t) :
    NormalizedDivisor t divisor shift scale b :=
  ⟨(stable .x11 (by decide)).trans h.shiftWord,(stable .x13 (by decide)).trans h.opposite,
    h.shiftFit,h.scaleValue,(stable .x23 (by decide)).trans h.count,
    (stable .x12 (by decide)).trans h.leadingWord,h.lower,h.upper,h.exactValue,
    (stable .x24 (by decide)).trans h.mask⟩

structure RadixLoopPosition (s : State) (numerator remaining : Nat) (divisor buffer settled : List Nat) : Prop where
  pc : s.pc=BitVec.ofNat 64 (4096+4*(if remaining=0 then 1309 else 1236))
  count : s.getReg .x6=BitVec.ofNat 64 remaining
  window : ∀ j, remaining=j+1 → s.getReg .x27=wordAddress (s.getReg .x10) (8*j)
  destination : s.getReg .x10=remainderAddress
  bufferLength : buffer.length=remaining+divisor.length
  bufferRoom : buffer.length≤256
  settledRoom : remaining+settled.length≤256
  bufferValid : ValidLimbs buffer
  settledValid : ValidLimbs settled
  bufferStored : DigitsFrom s (s.getReg .x10) 0 buffer
  quotientStored : DigitsFrom s (s.getReg .x16) remaining settled
  value : limbValue buffer+limbValue settled*limbValue divisor*limbBase^remaining=numerator
  bound : limbValue buffer<limbValue divisor*limbBase^remaining

structure RadixLoopResult (s t : State) (numerator slots : Nat) (divisor quotient remainder : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1309)
  quotientStored : DigitsFrom t (s.getReg .x16) 0 quotient
  remainderStored : DigitsFrom t (s.getReg .x10) 0 remainder
  qLength : quotient.length=slots
  rLength : remainder.length=divisor.length
  qValid : ValidLimbs quotient
  rValid : ValidLimbs remainder
  qValue : limbValue quotient=numerator/limbValue divisor
  rValue : limbValue remainder=numerator%limbValue divisor
  stable : LoopStable s t
  memory : ∀ addr, DigitUntouched addr (s.getReg .x16) → DigitUntouched addr (s.getReg .x10) →
    t.getMem addr=s.getMem addr

theorem run_radixLoop (s : State) (numerator remaining shift scale b : Nat)
    (divisor buffer settled : List Nat)
    (position : RadixLoopPosition s numerator remaining divisor buffer settled)
    (norm : NormalizedDivisor s divisor shift scale b) (layout : LoopLayout s)
    (den : Stores s (s.getReg .x18) false divisor) (positive : 0<limbValue divisor)
    (width : 2≤divisor.length) :
    ∃ t steps cycles quotient remainder, Runs Program.image s t steps cycles ∧
      cycles≤remaining*(60+41*divisor.length) ∧
      RadixLoopResult s t numerator (remaining+settled.length) divisor quotient remainder := by
  induction remaining generalizing s buffer settled with
  | zero =>
    have value : limbValue buffer+limbValue settled*limbValue divisor=numerator := by simpa using position.value
    have bound : limbValue buffer<limbValue divisor := by simpa using position.bound
    have exact := radix_window_done _ _ _ _ positive value bound
    exact ⟨s,0,0,settled,buffer,Runs.zero _ _,by simp,by simpa using position.pc,
      position.quotientStored,position.bufferStored,by simp,by simpa using position.bufferLength,
      position.settledValid,position.bufferValid,exact.1,exact.2,fun _ _ => rfl,fun _ _ _ => rfl⟩
  | succ offset ih =>
    have len : buffer.length=offset+(divisor.length+1) := by
      have := position.bufferLength; omega
    have room := position.bufferRoom
    have space : offset+divisor.length<256 := by omega
    have rSafe : SlotSafe (s.getReg .x10) := by rw [position.destination]; exact layout.remainderSafe
    have dSafe := layout.divisorSafe
    have apart : SlotsDisjoint (s.getReg .x18) (s.getReg .x10) := by
      rw [position.destination]; exact layout.divisorRemainder
    have qApart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10) := by
      rw [position.destination]; exact layout.quotientRemainder
    let window := buffer.drop offset
    let left := window.take divisor.length
    let high := window[divisor.length]?.getD 0
    have wLen : window.length=divisor.length+1 := by simp [window,len]
    have same : left.length=divisor.length := by simp [left,wLen]
    have valid : ValidLimbs window := fun x h => position.bufferValid x (List.mem_of_mem_drop h)
    have lValid : ValidLimbs left := fun x h => valid x (List.mem_of_mem_take h)
    have hFit : high<limbBase := optionalLimb_valid window _ valid
    have whole : limbValue (left++[high])=limbValue window :=
      limbValue_take_one_high window _ (by omega) (by omega)
    have windowValue : limbValue window=limbValue buffer/limbBase^offset := by
      simpa only [window,limbBase,← pow_mul] using
        limbValue_drop_prefix buffer offset (by omega) position.bufferValid
    have invariant : RadixInvariant limbBase numerator (limbValue divisor) offset
        (limbValue settled) (limbValue buffer) := ⟨position.value,position.bound⟩
    have update := radix_window_step limbBase numerator (limbValue divisor) offset
      (limbValue settled) (limbValue buffer) (by decide) positive invariant
    have small : limbValue (left++[high])/limbValue divisor<limbBase := by
      rw [whole,windowValue]
      exact update.1
    have lowStored : DigitsFrom s (s.getReg .x10) offset left := by
      intro j index
      have active : j<divisor.length := by omega
      have item := position.bufferStored (offset+j) (by omega)
      rw [Nat.zero_add] at item
      simpa only [left,window,List.getElem?_take,if_pos active,List.getElem?_drop] using item
    have highStored : s.getMem (limbAddress (s.getReg .x10) (offset+left.length))=BitVec.ofNat 64 high := by
      have item := position.bufferStored (offset+divisor.length) (by omega)
      rw [Nat.zero_add] at item
      simpa only [same,high,window,List.getElem?_drop] using item
    have denStored : DigitsFrom s (s.getReg .x18) 0 divisor := by
      intro j index
      simpa only [Nat.zero_add,List.getElem?_eq_getElem index,Option.getD_some] using
        den.2.2.2.2.2.2 ⟨j,index⟩
    obtain ⟨computed,cSteps,cCycles,remainder,cRun,cCost,r⟩ :=
      run_applyWindow s offset high shift scale b left divisor norm (by simpa using position.pc)
        width same space (position.window offset rfl) lowStored highStored lValid hFit rSafe dSafe apart
        den.2.2.2.1 denStored positive small
    let digit := limbValue (left++[high])/limbValue divisor
    have rp := r.stable .x10 (by decide)
    have qp := r.stable .x16 (by decide)
    obtain ⟨next,wRun,w⟩ := run_writeRadixDigit computed offset digit (by omega) r.pc
      ((r.stable .x6 (by decide)).trans position.count)
      (by rw [r.stable .x27 (by decide),rp]; exact position.window offset rfl)
      r.quotient (by rw [qp]; exact layout.quotientSafe)
    have stable : LoopStable s next := by
      intro reg member
      exact (w.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
        (by fin_cases member <;> decide)).trans (r.stable reg (by fin_cases member <;> decide))
    have memory (addr : Word) (qOut : DigitUntouched addr (s.getReg .x16))
        (rOut : DigitUntouched addr (s.getReg .x10)) : next.getMem addr=s.getMem addr := by
      rw [w.memory,qp,if_neg (qOut offset (by omega)),r.memory]
      intro j index
      exact rOut (offset+j) (by omega)
    have dest := stable .x10 (by decide)
    have qBase := stable .x16 (by decide)
    have dBase := stable .x18 (by decide)
    have denNext : Stores next (next.getReg .x18) false divisor := by
      rw [dBase]
      apply stores_of_slot_memory s next _ _ _ den
      intro index inside
      apply memory
      · intro j active
        exact wordAddress_separate dSafe layout.quotientSafe layout.quotientDivisor.symm
          index (16+8*j) inside (by unfold Program.integerBytes; omega)
      · intro j active
        exact wordAddress_separate dSafe rSafe apart index (16+8*j) inside (by unfold Program.integerBytes; omega)
    let newBuffer := buffer.take offset ++ remainder.take divisor.length
    let settledNext := digit::settled
    have bufferLength : newBuffer.length=offset+divisor.length := by
      simp [newBuffer,Nat.min_eq_left (show offset≤buffer.length by omega),r.length]
    have term : digit=(limbValue buffer/limbBase^offset)/limbValue divisor := by
      dsimp only [digit]
      rw [whole,windowValue]
    have rExact : limbValue remainder=(limbValue buffer/limbBase^offset)%limbValue divisor := by
      rw [r.value,whole,windowValue]
    have rSmall : limbValue remainder<limbBase^divisor.length := by
      rw [rExact]
      exact (Nat.mod_lt _ positive).trans (limbValue_lt_pow _ den.2.2.2.1)
    have newValue := radix_replace_value buffer remainder offset divisor.length (by omega)
      (by have := r.length; omega) position.bufferValid r.valid rSmall
    have nextValue : limbValue newBuffer+limbValue settledNext*limbValue divisor*limbBase^offset=numerator := by
      change limbValue (buffer.take offset++remainder.take divisor.length)+
        (digit+limbBase*limbValue settled)*limbValue divisor*limbBase^offset=numerator
      rw [newValue,rExact,term]
      convert update.2.1 using 1 <;> ring
    have nextBound : limbValue newBuffer<limbValue divisor*limbBase^offset := by
      change limbValue (buffer.take offset++remainder.take divisor.length)<_
      rw [newValue,rExact]
      exact update.2.2
    have nextBuffer : DigitsFrom next (next.getReg .x10) 0 newBuffer := by
      intro j inside
      rw [dest,Nat.zero_add,w.memory,qp,if_neg]
      · by_cases low : j<offset
        · rw [r.memory]
          · have keep := position.bufferStored j (by omega)
            rw [Nat.zero_add] at keep
            have size : (buffer.take offset).length=offset := by simp [Nat.min_eq_left (show offset≤buffer.length by omega)]
            simpa only [newBuffer,List.getElem?_append_left (by rwa [size]),
              List.getElem?_take,if_pos low] using keep
          · intro k active
            exact slotLimb_distinct rSafe _ _ (by unfold Program.limbCapacity; omega)
              (by unfold Program.limbCapacity; omega) (by omega)
        · let k := j-offset
          have index : k<divisor.length := by omega
          have indexR : k<remainder.length := by rw [r.length]; omega
          have jEq : offset+k=j := by dsimp [k]; omega
          have atCell := r.stored k indexR
          rw [jEq] at atCell
          have size : (buffer.take offset).length=offset := by simp [Nat.min_eq_left (show offset≤buffer.length by omega)]
          change computed.getMem (limbAddress (s.getReg .x10) j)=
            BitVec.ofNat 64 ((buffer.take offset ++ remainder.take divisor.length)[j]?.getD 0)
          have ge : (buffer.take offset).length≤j := by rw [size]; exact Nat.le_of_not_gt low
          rw [List.getElem?_append_right ge,size,List.getElem?_take,if_pos (show j-offset<divisor.length from index)]
          exact atCell
      · exact wordAddress_separate rSafe layout.quotientSafe qApart.symm (16+8*j) (16+8*offset)
          (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)
    have nextSettled : DigitsFrom next (next.getReg .x16) offset settledNext := by
      intro j inside
      rw [qBase,w.memory,qp]
      cases j with
      | zero => simp [settledNext,digit]
      | succ j =>
        have index : j<settled.length := by simpa [settledNext] using inside
        have diff : limbAddress (s.getReg .x16) (offset+(j+1))≠limbAddress (s.getReg .x16) offset :=
          slotLimb_distinct layout.quotientSafe _ _ (by unfold Program.limbCapacity; have := position.settledRoom; omega)
            (by unfold Program.limbCapacity; omega) (by omega)
        rw [if_neg diff,r.memory]
        · have keep := position.quotientStored j index
          simpa [settledNext,Nat.add_assoc,Nat.add_comm 1 j] using keep
        · intro k active
          exact wordAddress_separate layout.quotientSafe rSafe qApart (16+8*(offset+(j+1)))
            (16+8*(offset+k)) (by unfold Program.integerBytes; have := position.settledRoom; omega)
            (by unfold Program.integerBytes; omega)
    have nextPos : RadixLoopPosition next numerator offset divisor newBuffer settledNext := by
      refine ⟨w.pc,w.remaining,?_,dest.trans position.destination,bufferLength,by omega,?_,?_,?_,
        nextBuffer,nextSettled,nextValue,nextBound⟩
      · intro j h
        rw [dest,← rp,← show offset-1=j by omega]
        exact w.next (by omega)
      · simp only [settledNext,List.length_cons]; have := position.settledRoom; omega
      · intro x member
        rcases List.mem_append.mp member with small | large
        · exact position.bufferValid x (List.mem_of_mem_take small)
        · exact r.valid x (List.mem_of_mem_take large)
      · intro x member
        rcases List.mem_cons.mp member with h | h
        · rw [h,term]; exact update.1
        · exact position.settledValid x h
    obtain ⟨finish,steps,cycles,quotient,out,rRun,rCost,result⟩ :=
      ih next newBuffer settledNext nextPos (norm.withRegisters stable)
        (layout.of_registers stable.preserved) denNext
    refine ⟨finish,_,_,quotient,out,(cRun.thenDo wRun).thenDo rRun,?_,result.pc,?_,?_,?_,
      result.rLength,result.qValid,result.rValid,result.qValue,result.rValue,stable.trans result.stable,?_⟩
    · rw [Nat.succ_mul]
      omega
    · simpa only [qBase] using result.quotientStored
    · simpa only [dest] using result.remainderStored
    · rw [result.qLength]
      simp only [settledNext,List.length_cons]
      omega
    · intro addr qOut rOut
      rw [result.memory addr (by rwa [qBase]) (by rwa [dest]),memory addr qOut rOut]

end HermiteSVP.RiscvCandidate.RadixDivision
