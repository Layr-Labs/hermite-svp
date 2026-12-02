import RiscvCandidate.ProgramRadixInitialize
import RiscvCandidate.ProgramRadixFinish

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (LoopLayout LoopPreserved remainderAddress)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem untouched_of_outside (addr base : Word) (outside : OutsideSlot addr base) :
    DigitUntouched addr base := fun j inside => outside (16+8*j) (by omega)

private theorem untouched_header (base : Word) (safe : SlotSafe base) (offset : Nat)
    (header : offset≤8) : DigitUntouched (wordAddress base offset) base := by
  intro j index equal
  have eq := (wordAddress_injective safe offset (16+8*j)
    (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)).mp equal
  omega

theorem run_radixLong (s : State) (negative : Bool) (numerator divisor : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1184))
    (nreg : s.getReg .x6=BitVec.ofNat 64 numerator.length)
    (dreg : s.getReg .x5=BitVec.ofNat 64 divisor.length)
    (num : Stores s (s.getReg .x17) negative numerator)
    (den : Stores s (s.getReg .x18) false divisor)
    (width : 2≤divisor.length) (long : divisor.length≤numerator.length) (room : numerator.length<256)
    (positive : 0<limbValue divisor)
    (target : s.getReg .x10=remainderAddress) (layout : LoopLayout s) (normalize : RadixNormalizer) :
    let slots := numerator.length-divisor.length+1
    ∃ t steps cycles q r, Runs Program.image s t steps cycles ∧
      cycles≤67+6*numerator.length+8*(slots+divisor.length)+(60+41*divisor.length)*slots ∧
      ProgramDiv.LoopResult s t negative numerator divisor q r := by
  dsimp only
  let slots := numerator.length-divisor.length+1
  have rSafe : SlotSafe (s.getReg .x10) := by rw [target]; exact layout.remainderSafe
  have qApart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10) := by rw [target]; exact layout.quotientRemainder
  obtain ⟨ready,initSteps,shift,scale,b,initRun,initCost,norm,init⟩ :=
    initializeRadix s negative numerator divisor pc nreg dreg num den width long room target layout
  have readyLayout := layout.of_registers init.stable
  have rq := init.stable .x16 (by simp)
  have rd := init.stable .x18 (by simp)
  have denReady : Stores ready (ready.getReg .x18) false divisor := by
    rw [rd]
    apply stores_of_slot_memory s ready _ _ _ den
    intro off inside
    apply init.memory
    · exact outside_of_disjoint layout.divisorSafe layout.quotientSafe layout.quotientDivisor.symm off inside
    · rw [target]
      exact outside_of_disjoint layout.divisorSafe layout.remainderSafe layout.divisorRemainder off inside
  obtain ⟨computed,loopSteps,loopCycles,rawQ,rawR,loopRun,loopCost,result⟩ :=
    run_radixLoop ready (limbValue numerator) slots shift scale b divisor (numerator++[0]) []
      init.position norm readyLayout denReady positive width
  have qBase := (result.stable .x16 (by decide)).trans rq
  have rBase := (result.stable .x10 (by decide)).trans init.dest
  have qLen : rawQ.length=slots := by simpa using result.qLength
  have rawFrameQ (off : Nat) (header : off≤8) :
      computed.getMem (wordAddress (ready.getReg .x16) off)=ready.getMem (wordAddress (ready.getReg .x16) off) := by
    apply result.memory
    · exact untouched_header _ readyLayout.quotientSafe off header
    · apply untouched_of_outside
      rw [rq,init.dest]
      exact outside_of_disjoint layout.quotientSafe rSafe qApart off (by omega)
  have rawFrameR (off : Nat) (header : off≤8) :
      computed.getMem (wordAddress (ready.getReg .x10) off)=ready.getMem (wordAddress (ready.getReg .x10) off) := by
    apply result.memory
    · apply untouched_of_outside
      rw [rq,init.dest]
      exact outside_of_disjoint rSafe layout.quotientSafe qApart.symm off (by omega)
    · apply untouched_header _ (by rw [init.dest]; exact rSafe) off header
  have qRaw : RawStores computed (computed.getReg .x16) false rawQ := by
    rw [result.stable .x16 (by decide)]
    refine ⟨?_,?_,by rw [qLen]; change slots≤256; dsimp [slots]; omega,result.qValid,?_⟩
    · have sign : computed.getMem (ready.getReg .x16)=ready.getMem (ready.getReg .x16) := by
        simpa [wordAddress] using rawFrameQ 0 (by decide)
      rw [sign]; exact init.quotientSign
    · change computed.getMem (wordAddress (ready.getReg .x16) 8)=_
      rw [rawFrameQ 8 (by decide),qLen]
      exact init.quotientLength
    · intro j
      simpa only [Nat.zero_add,List.getElem?_eq_getElem j.isLt,Option.getD_some] using
        result.quotientStored j j.isLt
  have rRaw : RawStores computed (computed.getReg .x10) false rawR := by
    rw [result.stable .x10 (by decide)]
    refine ⟨?_,?_,by rw [result.rLength]; change divisor.length≤256; omega,result.rValid,?_⟩
    · have sign : computed.getMem (ready.getReg .x10)=ready.getMem (ready.getReg .x10) := by
        simpa [wordAddress] using rawFrameR 0 (by decide)
      rw [sign]; exact init.remainderSign
    · change computed.getMem (wordAddress (ready.getReg .x10) 8)=_
      rw [rawFrameR 8 (by decide),result.rLength]
      exact init.remainderLength
    · intro j
      simpa only [Nat.zero_add,List.getElem?_eq_getElem j.isLt,Option.getD_some] using
        result.remainderStored j j.isLt
  obtain ⟨finish,finishSteps,q,r,finishRun,finishCost,out⟩ :=
    run_radixFinalize computed rawQ rawR result.pc qRaw rRaw
      (by rw [qBase]; exact layout.quotientSafe) (by rwa [rBase])
      (by rwa [qBase,rBase]) normalize
  have memory (addr : Word) (qOut : OutsideSlot addr (s.getReg .x16))
      (rOut : OutsideSlot addr (s.getReg .x10)) : finish.getMem addr=s.getMem addr := by
    rw [out.memory addr (by rwa [qBase]) (by rwa [rBase])]
    rw [result.memory addr (untouched_of_outside _ _ (by rwa [rq]))
      (untouched_of_outside _ _ (by rwa [init.dest])),init.memory addr qOut rOut]
  refine ⟨finish,_,_,q,r,(initRun.thenDo loopRun).thenDo finishRun,?_,
    out.pc,?_,?_,?_,?_,out.qValue.trans result.qValue,out.rValue.trans result.rValue,
    (init.stable.trans result.stable.preserved).trans out.stable,out.counter,?_⟩
  · rw [qLen,result.rLength] at finishCost
    change initSteps+loopCycles+finishSteps ≤
      67+6*numerator.length+8*(slots+divisor.length)+(60+41*divisor.length)*slots
    rw [Nat.mul_comm slots] at loopCost
    omega
  · simpa only [qBase] using out.quotient
  · simpa only [rBase,target] using out.remainder
  · apply stores_of_slot_memory s finish _ _ _ num
    intro off inside
    exact memory _ (outside_of_disjoint layout.numeratorSafe layout.quotientSafe layout.numeratorQuotient off inside)
      (outside_of_disjoint layout.numeratorSafe rSafe (by rw [target]; exact layout.numeratorRemainder) off inside)
  · apply stores_of_slot_memory s finish _ _ _ den
    intro off inside
    exact memory _ (outside_of_disjoint layout.divisorSafe layout.quotientSafe layout.quotientDivisor.symm off inside)
      (outside_of_disjoint layout.divisorSafe rSafe (by rw [target]; exact layout.divisorRemainder) off inside)
  · intro addr qOut rOut _ _
    apply memory addr qOut
    intro off inside
    rw [target]
    exact rOut off inside

end HermiteSVP.RiscvCandidate.RadixDivision
