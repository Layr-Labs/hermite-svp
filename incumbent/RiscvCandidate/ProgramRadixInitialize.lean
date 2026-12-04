import RiscvCandidate.ProgramRadixSetup

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (LoopLayout LoopPreserved remainderAddress)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure InitializedRadix (s t : State) (numerator divisor : List Nat) : Prop where
  position : RadixLoopPosition t (limbValue numerator) (numerator.length-divisor.length+1)
    divisor (numerator++[0]) []
  stable : LoopPreserved s t
  dest : t.getReg .x10=s.getReg .x10
  quotientSign : t.getMem (t.getReg .x16)=0
  quotientLength : t.getMem (t.getReg .x16+8)=BitVec.ofNat 64 (numerator.length-divisor.length+1)
  remainderSign : t.getMem (t.getReg .x10)=0
  remainderLength : t.getMem (t.getReg .x10+8)=BitVec.ofNat 64 divisor.length
  memory : ∀ addr, OutsideSlot addr (s.getReg .x16) → OutsideSlot addr (s.getReg .x10) →
    t.getMem addr=s.getMem addr

theorem initializeRadix (s : State) (negative : Bool) (numerator divisor : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1184))
    (nreg : s.getReg .x6=BitVec.ofNat 64 numerator.length)
    (dreg : s.getReg .x5=BitVec.ofNat 64 divisor.length)
    (num : Stores s (s.getReg .x17) negative numerator)
    (den : Stores s (s.getReg .x18) false divisor)
    (width : 2≤divisor.length) (long : divisor.length≤numerator.length) (room : numerator.length<256)
    (target : s.getReg .x10=remainderAddress) (layout : LoopLayout s) :
    ∃ t steps shift scale b, Runs Program.image s t steps steps ∧ steps≤46+6*numerator.length ∧
      NormalizedDivisor t divisor shift scale b ∧ InitializedRadix s t numerator divisor := by
  have remainderSafe : SlotSafe (s.getReg .x10) := by rw [target]; exact layout.remainderSafe
  have apart : SlotsDisjoint (s.getReg .x17) (s.getReg .x10) := by rw [target]; exact layout.numeratorRemainder
  have qApart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10) := by rw [target]; exact layout.quotientRemainder
  have positive : 0<numerator.length := by omega
  obtain ⟨normalized,ns,shift,scale,b,normalRun,normalCost,normalPC,norm,normalStable,normalMem⟩ :=
    run_radixDivisor s divisor pc dreg den width layout.divisorSafe
  obtain ⟨copyStart,prepareRun,prepare⟩ := run_copySetup normalized normalPC
  have copyRegisters (reg : Reg) (member : reg∈[Reg.x2,.x6,.x10,.x16,.x17,.x18,.x19,.x20]) :
      copyStart.getReg reg=s.getReg reg :=
    (prepare.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
      (by fin_cases member <;> decide)).trans (normalStable reg member)
  have copyMemory (addr : Word) : copyStart.getMem addr=s.getMem addr :=
    (prepare.memory addr).trans (normalMem addr)
  have copyPosition : CopyPosition copyStart negative numerator 0 numerator.length := by
    refine ⟨by simp,by simpa [positive.ne'] using prepare.pc,?_,?_,?_,?_,?_,
      by rw [copyRegisters .x17 (by decide)]; exact layout.numeratorSafe,
      by rwa [copyRegisters .x10 (by decide)],by rwa [copyRegisters .x17 (by decide),copyRegisters .x10 (by decide)]⟩
    · rw [prepare.source,prepare.stable .x17 (by decide) (by decide) (by decide)]
      simp [wordAddress]
    · rw [prepare.dest,prepare.stable .x10 (by decide) (by decide) (by decide)]
      simp [wordAddress]
    · exact prepare.count.trans ((normalStable .x6 (by decide)).trans nreg)
    · rw [copyRegisters .x17 (by decide)]
      exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ num copyMemory
    · intro i impossible; omega
  obtain ⟨copied,copyRun,copy⟩ := run_copyNumerator copyPosition
  have copiedRegs (reg : Reg) (member : reg∈[Reg.x2,.x6,.x10,.x16,.x17,.x18,.x19,.x20]) :
      copied.getReg reg=s.getReg reg :=
    (copy.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
      (by fin_cases member <;> decide) (by fin_cases member <;> decide)).trans (copyRegisters reg member)
  have copyKeeps (reg : Reg) (member : reg∈[Reg.x11,.x12,.x13,.x23,.x24]) :
      copied.getReg reg=normalized.getReg reg :=
    (copy.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
      (by fin_cases member <;> decide) (by fin_cases member <;> decide)).trans
      (prepare.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
        (by fin_cases member <;> decide))
  have copiedDest : copied.getReg .x15=wordAddress (copied.getReg .x10) (8*numerator.length) := by
    rw [copy.stable .x10 (by decide) (by decide) (by decide) (by decide)]
    exact copy.dest
  obtain ⟨padded,padRun,pad⟩ := run_windowSetup copied numerator.length divisor.length long room copy.pc
    ((copiedRegs .x6 (by decide)).trans nreg) ((copyKeeps .x23 (by decide)).trans norm.count)
    copiedDest (by rwa [copiedRegs .x10 (by decide)])
  have paddedRegs (reg : Reg) (member : reg∈[Reg.x2,.x10,.x16,.x17,.x18,.x19,.x20]) :
      padded.getReg reg=s.getReg reg :=
    (pad.stable reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
      (by fin_cases member <;> decide)).trans (copiedRegs reg (by fin_cases member <;> decide))
  obtain ⟨t,headerRun,header⟩ := run_radixHeaders padded pad.pc
    (by rw [paddedRegs .x16 (by decide)]; exact layout.quotientSafe)
    (by rwa [paddedRegs .x10 (by decide)])
  have dest : t.getReg .x10=s.getReg .x10 := (header.stable .x10).trans (paddedRegs .x10 (by decide))
  have rp := paddedRegs .x10 (by decide)
  have qp := paddedRegs .x16 (by decide)
  have memHeaders (addr : Word) : t.getMem addr =
      if addr=s.getReg .x10 then 0 else
      if addr=s.getReg .x10+8 then BitVec.ofNat 64 divisor.length else
      if addr=s.getReg .x16 then 0 else
      if addr=s.getReg .x16+8 then BitVec.ofNat 64 (numerator.length-divisor.length+1) else
      padded.getMem addr := by
    rw [header.memory,rp,qp,pad.count,pad.stable .x23 (by decide) (by decide) (by decide),
      copyKeeps .x23 (by decide),norm.count]
  have preserveNorm (reg : Reg) (member : reg∈[Reg.x11,.x12,.x13,.x23,.x24]) :
      t.getReg reg=normalized.getReg reg :=
    (header.stable reg).trans ((pad.stable reg (by fin_cases member <;> decide)
      (by fin_cases member <;> decide) (by fin_cases member <;> decide)).trans (copyKeeps reg member))
  have paddedMemory (addr : Word) : padded.getMem addr=if addr=limbAddress (s.getReg .x10) numerator.length then
      0 else copied.getMem addr := by rw [pad.memory,copiedRegs .x10 (by decide)]
  have copiedDigit (i : Nat) (index : i<numerator.length) :
      copied.getMem (limbAddress (s.getReg .x10) i)=BitVec.ofNat 64 (numerator[i]?.getD 0) := by
    have item := copy.copied i index
    rw [Nat.zero_add,copyRegisters .x10 (by decide)] at item
    exact item
  have buffer : DigitsFrom t (t.getReg .x10) 0 (numerator++[0]) := by
    intro i inBuffer
    have iRoom : i<256 := by simp at inBuffer; omega
    have headerDiff := ProgramNormalize.limb_ne_headers remainderSafe i iRoom
    have qOutside : OutsideSlot (limbAddress (s.getReg .x10) i) (s.getReg .x16) :=
      outside_of_disjoint remainderSafe layout.quotientSafe qApart.symm (16+8*i) (by omega)
    have q0 : limbAddress (s.getReg .x10) i≠s.getReg .x16 := by
      simpa [wordAddress] using qOutside 0 (by decide)
    have q8 : limbAddress (s.getReg .x10) i≠s.getReg .x16+8 := qOutside 8 (by decide)
    have r0 : limbAddress (s.getReg .x10) i≠s.getReg .x10 := headerDiff.1
    have r8 : limbAddress (s.getReg .x10) i≠s.getReg .x10+8 := headerDiff.2
    rw [dest,Nat.zero_add,memHeaders,if_neg r0,if_neg r8,if_neg q0,if_neg q8,paddedMemory]
    by_cases active : i<numerator.length
    · have different : limbAddress (s.getReg .x10) i≠limbAddress (s.getReg .x10) numerator.length :=
        slotLimb_distinct remainderSafe _ _ iRoom room (by omega)
      rw [if_neg different,List.getElem?_append_left active]
      exact copiedDigit i active
    · have atTop : i=numerator.length := by simp at inBuffer; omega
      subst i
      rw [if_pos rfl,List.getElem?_append_right (by omega),Nat.sub_self]
      rfl
  have valid : ValidLimbs (numerator++[0]) := by
    intro x h
    rcases List.mem_append.mp h with member | member
    · exact num.2.2.2.1 x member
    · simpa [List.mem_singleton.mp member] using (show 0<limbBase by decide)
  have value : limbValue (numerator++[0])=limbValue numerator := by simp [limbValue_append,limbValue]
  have position : RadixLoopPosition t (limbValue numerator) (numerator.length-divisor.length+1)
      divisor (numerator++[0]) [] := by
    refine ⟨?_,(header.stable .x6).trans pad.count,?_,dest.trans target,?_,?_,?_,valid,by simp [ValidLimbs],
      buffer,?_,by simp [limbValue,value],?_⟩
    · simpa using header.pc
    · intro j h
      have same : j=numerator.length-divisor.length := by omega
      rw [same,header.stable .x27,pad.pointer,dest,copiedRegs .x10 (by decide)]
    · simp; omega
    · simp; omega
    · simp; omega
    · intro i h; simp at h
    · rw [value]
      exact radix_buffer_initial numerator divisor num.2.2.2.1 long (by omega) den.2.2.2.2.2.1
  have qOutside (i : Nat) (inside : i<4096) : OutsideSlot (wordAddress (s.getReg .x16) i) (s.getReg .x10) :=
    outside_of_disjoint layout.quotientSafe remainderSafe qApart i inside
  have qDiff : s.getReg .x16+8≠s.getReg .x16 := by
    simpa [wordAddress] using (wordAddress_injective layout.quotientSafe 8 0 (by decide) (by decide)).not.mpr (by decide)
  have rDiff : s.getReg .x10+8≠s.getReg .x10 := by
    simpa [wordAddress] using (wordAddress_injective remainderSafe 8 0 (by decide) (by decide)).not.mpr (by decide)
  refine ⟨t,_,shift,scale,b,(((normalRun.thenDo prepareRun).thenDo copyRun).thenDo padRun).thenDo headerRun,by omega,
    ?_,position,?_,dest,?_,?_,?_,?_,?_⟩
  · exact ⟨(preserveNorm .x11 (by decide)).trans norm.shiftWord,(preserveNorm .x13 (by decide)).trans norm.opposite,
      norm.shiftFit,norm.scaleValue,(preserveNorm .x23 (by decide)).trans norm.count,
      (preserveNorm .x12 (by decide)).trans norm.leadingWord,norm.lower,norm.upper,norm.exactValue,
      (preserveNorm .x24 (by decide)).trans norm.mask⟩
  · intro reg member
    exact (header.stable reg).trans (paddedRegs reg (by fin_cases member <;> decide))
  · have other := qOutside 0 (by decide)
    have zero : s.getReg .x16≠s.getReg .x10 := by simpa [wordAddress] using other 0 (by decide)
    have eight : s.getReg .x16≠s.getReg .x10+8 := by simpa [wordAddress] using other 8 (by decide)
    rw [header.stable .x16,qp,memHeaders,if_neg zero,if_neg eight,if_pos rfl]
  · have other := qOutside 8 (by decide)
    have zero : s.getReg .x16+8≠s.getReg .x10 := by simpa [wordAddress] using other 0 (by decide)
    have eight : s.getReg .x16+8≠s.getReg .x10+8 := other 8 (by decide)
    rw [header.stable .x16,qp,memHeaders,if_neg zero,if_neg eight,if_neg qDiff,if_pos rfl]
  · rw [dest,memHeaders,if_pos rfl]
  · rw [dest,memHeaders,if_neg rDiff,if_pos rfl]
  · intro addr qOut rOut
    have q0 : addr≠s.getReg .x16 := by simpa [wordAddress] using qOut 0 (by decide)
    have r0 : addr≠s.getReg .x10 := by simpa [wordAddress] using rOut 0 (by decide)
    have hi : addr≠limbAddress (s.getReg .x10) numerator.length := rOut (16+8*numerator.length) (by omega)
    have misses (i : Nat) (index : i<numerator.length) : addr≠limbAddress (copyStart.getReg .x10) i := by
      rw [copyRegisters .x10 (by decide)]
      exact rOut (16+8*i) (by omega)
    have r8 : addr≠s.getReg .x10+8 := rOut 8 (by decide)
    have q8 : addr≠s.getReg .x16+8 := qOut 8 (by decide)
    rw [memHeaders,if_neg r0,if_neg r8,if_neg q0,if_neg q8,
      paddedMemory,if_neg hi,copy.memory addr misses,copyMemory]

end HermiteSVP.RiscvCandidate.RadixDivision
