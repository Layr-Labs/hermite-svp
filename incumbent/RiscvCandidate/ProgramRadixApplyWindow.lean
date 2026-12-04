import RiscvCandidate.ProgramRadixWindowEstimate
import RiscvCandidate.ProgramRadixSubtract

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem run_applyWindow (s : State) (start high shift scale b : Nat)
    (left divisor : List Nat) (norm : NormalizedDivisor s divisor shift scale b)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1236))
    (width : 2≤divisor.length) (same : left.length=divisor.length) (space : start+divisor.length<256)
    (window : s.getReg .x27=wordAddress (s.getReg .x10) (8*start))
    (lo : DigitsFrom s (s.getReg .x10) start left)
    (hi : s.getMem (limbAddress (s.getReg .x10) (start+left.length))=BitVec.ofNat 64 high)
    (leftValid : ValidLimbs left) (highFit : high<limbBase) (rSafe : SlotSafe (s.getReg .x10))
    (dSafe : SlotSafe (s.getReg .x18)) (apart : SlotsDisjoint (s.getReg .x18) (s.getReg .x10))
    (denValid : ValidLimbs divisor) (den : DigitsFrom s (s.getReg .x18) 0 divisor)
    (positive : 0<limbValue divisor) (small : limbValue (left++[high])/limbValue divisor<limbBase) :
    ∃ t steps cycles remainder, Runs Program.image s t steps cycles ∧ cycles≤41*divisor.length+54 ∧
      Repaired s t start (limbValue (left++[high])) divisor remainder := by
  let n := limbValue (left++[high])
  obtain ⟨prepared,pSteps,pCycles,guess,pRun,pCost,p⟩ :=
    run_estimateWindow s start high shift scale b left divisor norm pc width same space window lo hi
      leftValid highFit rSafe positive small
  obtain ⟨tested,testRun,testPc,testRegs,testMem⟩ := run_testEstimate prepared guess p.fits p.pc p.factor
  have stable : DigitStable s tested := fun reg member => (testRegs reg).trans (p.stable reg member)
  have memory (addr : Word) : tested.getMem addr=s.getMem addr := (testMem addr).trans (p.memory addr)
  have qReg := (testRegs .x21).trans p.factor
  have rBase := stable .x10 (by decide)
  have dBase := stable .x18 (by decide)
  have run := pRun.thenDo testRun
  by_cases zero : guess=0
  · have actual : n/limbValue divisor=0 := Nat.eq_zero_of_le_zero (zero ▸ p.around.1)
    have bound : n<limbValue divisor := by
      have test := (Nat.div_lt_iff_lt_mul positive).mp (show n/limbValue divisor<1 by rw [actual]; decide)
      simpa using test
    have valid : ValidLimbs (left++[high]) := by
      intro x member
      rcases List.mem_append.mp member with lower | top
      · exact leftValid x lower
      · simpa [List.mem_singleton.mp top] using highFit
    refine ⟨tested,_,_,left++[high],run,by omega,by simpa [zero] using testPc,?_,?_,by simp [same],
      valid,?_,stable,fun addr _ => memory addr⟩
    · exact qReg.trans (congrArg _ (zero.trans actual.symm))
    · have low : DigitsFrom tested (s.getReg .x10) start left := fun j index => (memory _).trans (lo j index)
      have upper : tested.getMem (limbAddress (s.getReg .x10) (start+left.length))=BitVec.ofNat 64 high :=
        (memory _).trans hi
      intro j inside
      by_cases h : j<left.length
      · rw [List.getElem?_append_left h]; exact low j h
      · have atHigh : j=left.length := by simp at inside; omega
        subst j
        simpa [List.getElem?_append_right] using upper
    · exact (Nat.mod_eq_of_lt bound).symm
  have testedDen : DigitsFrom tested (tested.getReg .x18) 0 divisor := by
    intro j index; rw [dBase,memory]; exact den j index
  have testedLo : DigitsFrom tested (tested.getReg .x10) start left := by
    intro j index; rw [rBase,memory]; exact lo j index
  have testedWindow : tested.getReg .x27=wordAddress (tested.getReg .x10) (8*start) := by
    rw [stable .x27 (by decide),rBase]; exact window
  obtain ⟨subtracted,sSteps,sCycles,raw,top,borrow,sRun,sCost,state,subStable,subMem⟩ :=
    run_subtractWindow tested start high guess left divisor (by simpa [zero] using testPc)
      ((stable .x23 (by decide)).trans norm.count) qReg ((testRegs .x22).trans p.upper)
      ((stable .x24 (by decide)).trans norm.mask) testedWindow p.fits highFit leftValid denValid same
      (by omega) space testedLo testedDen (by rwa [rBase]) (by rwa [dBase]) (by rwa [dBase,rBase])
  have prefixStable := stable.trans subStable
  have rSub := prefixStable .x10 (by decide)
  have dSub := prefixStable .x18 (by decide)
  have subOutside (addr : Word) (outside : OutsideWindow addr (s.getReg .x10) start (divisor.length+1)) :
      subtracted.getMem addr=s.getMem addr :=
    (subMem addr (by rwa [rBase])).trans (memory addr)
  have denSub : DigitsFrom subtracted (subtracted.getReg .x18) 0 divisor := by
    intro j index
    rw [dSub,subOutside]
    · exact den j index
    · intro k inside
      exact wordAddress_separate dSafe rSafe apart (16+8*(0+j)) (16+8*(start+k))
        (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)
  obtain ⟨finish,cSteps,remainder,cRun,cCost,r⟩ := run_repairWindow subtracted start n guess top borrow 2 raw divisor
    state positive (by omega) space denValid denSub (by rwa [dSub]) (by rwa [rSub]) (by rwa [dSub,rSub])
    p.around.1 p.around.2
  refine ⟨finish,_,_,remainder,(run.thenDo sRun).thenDo cRun,by omega,r.pc,r.quotient,?_,r.length,r.valid,r.value,
    prefixStable.trans r.stable,?_⟩
  · simpa only [rSub] using r.stored
  · intro addr outside
    exact (r.memory addr (by rwa [rSub])).trans (subOutside addr outside)

end HermiteSVP.RiscvCandidate.RadixDivision
