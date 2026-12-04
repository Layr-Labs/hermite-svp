import RiscvCandidate.ProgramRadixRepair
import RiscvCandidate.ProgramRadixDigit

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub regSetReg regSetMem memSetMem regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private def prepareInstructions : List Instr :=
  [.ADDI .x28 .x27 0,.ADDI .x29 .x18 0,.ADDI .x30 .x27 0,.ADDI .x31 .x23 0,
    .ADDI .x25 .x0 0,.ADDI .x26 .x0 0]

private def prepareEnd (s : State) : State := prepareInstructions.foldl execInstrBr s

private structure PrepareResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1259)
  left : t.getReg .x28=s.getReg .x27
  right : t.getReg .x29=s.getReg .x18
  output : t.getReg .x30=s.getReg .x27
  count : t.getReg .x31=s.getReg .x23
  carry : t.getReg .x25=0#64
  borrow : t.getReg .x26=0#64
  stable : ∀ reg, reg≠.x28 → reg≠.x29 → reg≠.x30 → reg≠.x31 →
    reg≠.x25 → reg≠.x26 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

private theorem run_prepareDigits (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1253)) :
    ∃ t, Runs Program.image s t 6 6 ∧ PrepareResult s t := by
  have run : Runs Program.image s (prepareEnd s) 6 6 := by
    apply ProgramNormalize.run_path prepareInstructions [1253,1254,1255,1256,1257,1258] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [prepareInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [prepareEnd,prepareInstructions,execInstrBr,pcSet,pc,regSetReg,regZero,
    MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12]
  intro reg a b c d e f
  simp [a,b,c,d,e,f]

theorem run_subtractWindow (s : State) (start high guess : Nat) (left divisor : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1253))
    (count : s.getReg .x23=BitVec.ofNat 64 divisor.length)
    (qReg : s.getReg .x21=BitVec.ofNat 64 guess)
    (highWord : s.getReg .x22=BitVec.ofNat 64 high)
    (mask : s.getReg .x24=4294967295#64)
    (window : s.getReg .x27=wordAddress (s.getReg .x10) (8*start))
    (fits : guess<limbBase) (highFits : high<limbBase)
    (leftValid : ValidLimbs left) (denValid : ValidLimbs divisor)
    (same : left.length=divisor.length) (nonempty : 0<divisor.length)
    (space : start+divisor.length<256)
    (lo : DigitsFrom s (s.getReg .x10) start left)
    (den : DigitsFrom s (s.getReg .x18) 0 divisor)
    (rSafe : SlotSafe (s.getReg .x10)) (dSafe : SlotSafe (s.getReg .x18))
    (apart : SlotsDisjoint (s.getReg .x18) (s.getReg .x10)) :
    ∃ t steps cycles low finalHigh borrow, Runs Program.image s t steps cycles ∧
      cycles≤19*divisor.length+12 ∧
      RepairState t start (limbValue (left++[high])) guess finalHigh borrow low divisor ∧
      DigitStable s t ∧
      (∀ addr, OutsideWindow addr (s.getReg .x10) start (divisor.length+1) → t.getMem addr=s.getMem addr) := by
  obtain ⟨ready,readyRun,setup⟩ := run_prepareDigits s pc
  have position : FusedPosition ready (s.getReg .x10) (s.getReg .x18) (s.getReg .x10)
      left divisor start 0 guess 0 0 := by
    refine ⟨?_,setup.left.trans window,?_,setup.output.trans window,?_,?_,setup.carry,setup.borrow,?_,?_,?_⟩
    · simpa [same,Nat.ne_of_gt nonempty] using setup.pc
    · simpa [wordAddress] using setup.right
    · rw [setup.count,count,same]
    · exact (setup.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans qReg
    · exact (setup.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans mask
    · intro j inside; rw [setup.memory,lo j inside]
    · intro j inside; rw [setup.memory,den j inside]
  have layout : FusedLayout (s.getReg .x10) (s.getReg .x18) (s.getReg .x10) :=
    ⟨rSafe,dSafe,rSafe,Or.inl rfl,apart⟩
  obtain ⟨scanned,scanRun,scan⟩ := run_fusedScan ready _ _ _ left divisor start 0 guess 0 0
    same (by omega) (by omega) leftValid denValid fits (Nat.zero_le _) (by decide) layout position
  let raw := fusedScaleSub guess left divisor 0 0
  let last := subLimb high raw.carry raw.borrow
  have result := fusedScaleSub_spec guess left divisor 0 0 same leftValid denValid fits
    (Nat.zero_le _) (by decide)
  have lowLength : raw.digits.length=divisor.length := result.2.1.trans same
  have highAddress : scanned.getReg .x30+16=limbAddress (s.getReg .x10) (start+divisor.length) := by
    rw [scan.destPointer,pointer_limb,same]
  have held : FusedStable s scanned := by
    intro reg member
    have different : ∀ other∈[Reg.x28,.x29,.x30,.x31,.x25,.x26], reg≠other := by
      intro other otherMember
      fin_cases member <;> fin_cases otherMember <;> decide
    exact (scan.stable reg member).trans (setup.stable reg (different _ (by decide)) (different _ (by decide))
      (different _ (by decide)) (different _ (by decide)) (different _ (by decide)) (different _ (by decide)))
  have carryFits : raw.carry<limbBase := result.2.2.1.trans_lt fits
  have borrowFits : raw.borrow<2 := result.2.2.2.1
  obtain ⟨finish,tailRun,tail⟩ := run_terminalDigit scanned high raw.carry raw.borrow scan.pc
    ((held .x22 (by decide)).trans highWord) scan.carryReg scan.borrowReg
    ((held .x24 (by decide)).trans mask) highFits carryFits borrowFits
    (by rw [highAddress]; exact slotLimb_access rSafe _ (by change start+divisor.length<256; omega))
  have lastSpec := subLimb_correct high raw.carry raw.borrow highFits carryFits borrowFits
  have scalar := fused_terminal_spec guess left divisor high same leftValid denValid fits highFits
  have complete : limbValue (raw.digits++[last.1])+guess*limbValue divisor =
      limbValue (left++[high])+limbBase^(divisor.length+1)*last.2 := by
    simpa only [same] using scalar.2.2.2
  have stable : DigitStable s finish := by
    intro reg member
    have inScan : reg∈[Reg.x2,.x6,.x10,.x11,.x12,.x13,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27] := by
      fin_cases member <;> decide
    exact (tail.keep reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
      (by fin_cases member <;> decide)).trans (held reg inScan)
  have rBase := stable .x10 (by decide)
  refine ⟨finish,_,_,raw.digits,last.1,last.2,(readyRun.thenDo scanRun).thenDo tailRun,by omega,?_,stable,?_⟩
  · refine ⟨tail.pc,?_,fits,?_,?_,?_,?_,?_,lowLength,result.1,lastSpec.1,lastSpec.2.1,complete⟩
    · exact (tail.keep .x21 (by decide) (by decide) (by decide)).trans ((held .x21 (by decide)).trans qReg)
    · exact (stable .x23 (by decide)).trans count
    · rw [stable .x27 (by decide),rBase]; exact window
    · exact (stable .x24 (by decide)).trans mask
    · intro j inside
      have separate : limbAddress (s.getReg .x10) (start+j)≠limbAddress (s.getReg .x10) (start+divisor.length) :=
        slotLimb_distinct rSafe _ _ (by unfold Program.limbCapacity; omega)
          (by unfold Program.limbCapacity; omega) (by omega)
      rw [rBase,tail.memory,highAddress,if_neg separate]
      exact scan.written j inside
    · rw [rBase,lowLength,tail.memory,highAddress,if_pos rfl]
  · intro addr outside
    have highOutside := outside divisor.length (by omega)
    have scanOutside (j : Nat) (inside : j<left.length) : addr≠limbAddress (s.getReg .x10) (start+j) :=
      outside j (by omega)
    rw [tail.memory,highAddress,if_neg highOutside,scan.memory addr scanOutside,setup.memory]

end HermiteSVP.RiscvCandidate.RadixDivision
