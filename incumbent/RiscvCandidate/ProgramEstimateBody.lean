import RiscvCandidate.ProgramEstimatePrefixMath
import RiscvCandidate.ProgramEstimateDigit
import RiscvCandidate.ProgramEstimateTail

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (remainderAddress)
open ProgramDivSeed (wordNat wordSub regSetReg regSetMem memSetMem regZero pcSet)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure EstimateInputs (s : State) (numerator divisor : List Nat) (estimate : Nat) : Prop where
  pc : s.pc=BitVec.ofNat 64 (4096+4*1121)
  lower : divisor.length≤numerator.length
  upper : numerator.length≤divisor.length+1
  factor : s.getReg .x21=BitVec.ofNat 64 estimate
  high : s.getReg .x22=BitVec.ofNat 64 (numerator[divisor.length]?.getD 0)
  count : s.getReg .x23=BitVec.ofNat 64 divisor.length
  factorFits : estimate<limbBase
  around : limbValue numerator / limbValue divisor ≤ estimate ∧
    estimate ≤ limbValue numerator / limbValue divisor + 1

private def setupInstructions : List Instr :=
  [.ADDI .x24 .x0 (-1),.SRLI .x24 .x24 32,.ADDI .x28 .x17 0,.ADDI .x29 .x18 0,
    .ADDI .x30 .x10 0,.ADDI .x31 .x23 0,.ADDI .x25 .x0 0,.ADDI .x26 .x0 0]
private def setupEnd (s : State) : State := setupInstructions.foldl execInstrBr s

private structure SetupResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1129)
  mask : t.getReg .x24=4294967295#64
  left : t.getReg .x28=s.getReg .x17
  right : t.getReg .x29=s.getReg .x18
  output : t.getReg .x30=s.getReg .x10
  count : t.getReg .x31=s.getReg .x23
  carry : t.getReg .x25=0#64
  borrow : t.getReg .x26=0#64
  stable : ∀ reg, reg≠.x24 → reg≠.x28 → reg≠.x29 → reg≠.x30 → reg≠.x31 →
    reg≠.x25 → reg≠.x26 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

private theorem run_setup (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1121)) :
    ∃ t, Runs Program.image s t 8 8 ∧ SetupResult s t := by
  have run : Runs Program.image s (setupEnd s) 8 8 := by
    apply ProgramNormalize.run_path setupInstructions [1121,1122,1123,1124,1125,1126,1127,1128] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [setupInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [setupEnd,setupInstructions,execInstrBr,pcSet,pc,regSetReg,regZero,
    MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12]
  intro reg a b c d e f g
  simp [a,b,c,d,e,f,g]

def RawStable (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x2,.x10,.x16,.x17,.x18,.x19,.x20], t.getReg reg=s.getReg reg

structure RawDifference (s t : State) (numerator divisor : List Nat) (estimate : Nat)
    (low : List Nat) (high borrow : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if borrow=0 then 1171 else 1151))
  quotient : t.getReg .x21=BitVec.ofNat 64 estimate
  count : t.getReg .x23=BitVec.ofNat 64 divisor.length
  mask : t.getReg .x24=4294967295#64
  existing : RawStable s t
  memory : ∀ addr, OutsideSlot addr (s.getReg .x10) → t.getMem addr=s.getMem addr
  lowLength : low.length=divisor.length
  lowValid : ValidLimbs low
  highValid : high<limbBase
  borrowValid : borrow<2
  lowStored : DigitsFrom t (s.getReg .x10) 0 low
  highStored : t.getMem (limbAddress (s.getReg .x10) low.length)=BitVec.ofNat 64 high
  exactValue : limbValue (low++[high])+estimate*limbValue divisor =
    limbValue numerator+limbBase^(divisor.length+1)*borrow

theorem run_rawDifference (s : State) (negative : Bool) (numerator divisor : List Nat) (estimate : Nat)
    (args : EstimateInputs s numerator divisor estimate)
    (numStored : Stores s (s.getReg .x17) negative numerator)
    (denStored : Stores s (s.getReg .x18) false divisor)
    (dPos : 0<divisor.length) (shape : divisor.length<256)
    (layout : FusedLayout (s.getReg .x17) (s.getReg .x18) (s.getReg .x10)) :
    ∃ finish steps cycles low high borrow, Runs Program.image s finish steps cycles ∧
      cycles≤19*divisor.length+14 ∧ RawDifference s finish numerator divisor estimate low high borrow := by
  let left := numerator.take divisor.length
  let high := numerator[divisor.length]?.getD 0
  have leftCount : left.length=divisor.length := by rw [List.length_take,Nat.min_eq_left args.lower]
  have leftValid : ValidLimbs left :=
    fun d member => numStored.2.2.2.1 d (List.mem_of_mem_take member)
  have highValid : high<limbBase := optionalLimb_valid numerator _ numStored.2.2.2.1
  have dValid := denStored.2.2.2.1
  obtain ⟨ready,readyRun,setup⟩ := run_setup s args.pc
  have position : FusedPosition ready (s.getReg .x17) (s.getReg .x18) (s.getReg .x10)
      left divisor 0 estimate 0 0 := by
    refine ⟨?_,?_,?_,?_,?_,?_,setup.carry,setup.borrow,setup.mask,?_,?_⟩
    · simpa [leftCount,Nat.ne_of_gt dPos] using setup.pc
    · simpa [wordAddress] using setup.left
    · simpa [wordAddress] using setup.right
    · simpa [wordAddress] using setup.output
    · rw [setup.count,args.count,leftCount]
    · exact (setup.stable _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans args.factor
    · have original := read_prefix_at_start s _ negative numerator numStored divisor.length
      intro j inside
      rw [setup.memory,original j inside]
    · have original := read_copy_at_start s _ false divisor denStored
      intro j inside
      rw [setup.memory,original j inside]
  obtain ⟨scanned,scanRun,scan⟩ := run_fusedScan ready _ _ _ left divisor 0 estimate 0 0
    leftCount (by simpa [leftCount] using shape.le) leftValid dValid args.factorFits
    (Nat.zero_le _) (by decide) layout position
  let raw := fusedScaleSub estimate left divisor 0 0
  let last := subLimb high raw.carry raw.borrow
  have result := fusedScaleSub_spec estimate left divisor 0 0 leftCount leftValid dValid
    args.factorFits (Nat.zero_le _) (by decide)
  have lowLength : raw.digits.length=divisor.length := result.2.1.trans leftCount
  have highAddress : scanned.getReg .x30+16=limbAddress (s.getReg .x10) divisor.length := by
    have ptr : scanned.getReg .x30=wordAddress (s.getReg .x10) (8*divisor.length) := by
      simpa only [Nat.zero_add,leftCount] using scan.destPointer
    rw [ptr,pointer_limb]
  have held (reg : Reg) (member : reg ∈ [Reg.x2,.x10,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23]) :
      scanned.getReg reg=s.getReg reg := by
    have mem : reg∈[Reg.x2,.x10,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
      tauto
    have step := scan.stable reg mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact step.trans (setup.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have highWord : scanned.getReg .x22=BitVec.ofNat 64 high := (held _ (by simp)).trans args.high
  have mask := (scan.stable .x24 (by simp)).trans setup.mask
  have carryFits : raw.carry<limbBase := result.2.2.1.trans_lt args.factorFits
  have borrowFits : raw.borrow<2 := result.2.2.2.1
  obtain ⟨finish,tailRun,tail⟩ := run_terminalDigit scanned high raw.carry raw.borrow scan.pc
    highWord scan.carryReg scan.borrowReg mask highValid carryFits borrowFits
    (by rw [highAddress]; exact slotLimb_access layout.destSafe _ shape)
  have lastSpec := subLimb_correct high raw.carry raw.borrow highValid carryFits borrowFits
  have scalar := fused_terminal_spec estimate left divisor high leftCount leftValid dValid args.factorFits highValid
  have exactNumber : limbValue (left++[high])=limbValue numerator :=
    limbValue_take_one_high numerator divisor.length args.lower args.upper
  have complete : limbValue (raw.digits++[last.1])+estimate*limbValue divisor =
      limbValue numerator+limbBase^(divisor.length+1)*last.2 := by
    have equation := scalar.2.2.2
    rw [exactNumber,leftCount] at equation
    exact equation
  refine ⟨finish,_,_,raw.digits,last.1,last.2,(readyRun.thenDo scanRun).thenDo tailRun,?_,
    tail.pc,?_,?_,?_,?_,?_,lowLength,result.1,lastSpec.1,lastSpec.2.1,?_,?_,complete⟩
  · rw [leftCount]
    omega
  · exact (tail.keep .x21 (by decide) (by decide) (by decide)).trans ((held .x21 (by simp)).trans args.factor)
  · exact (tail.keep .x23 (by decide) (by decide) (by decide)).trans ((held .x23 (by simp)).trans args.count)
  · exact (tail.keep .x24 (by decide) (by decide) (by decide)).trans mask
  · intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact (tail.keep _ (by decide) (by decide) (by decide)).trans (held _ (by simp))
  · intro addr outside
    have highOutside : addr≠limbAddress (s.getReg .x10) divisor.length := outside _ (by omega)
    have scanOutside (j : Nat) (inside : j < left.length) :
        addr≠limbAddress (s.getReg .x10) (0+j) := outside _ (by omega)
    rw [tail.memory,highAddress,if_neg highOutside,scan.memory addr scanOutside,setup.memory]
  · intro j inside
    have outside : limbAddress (s.getReg .x10) (0+j) ≠ limbAddress (s.getReg .x10) divisor.length :=
      slotLimb_distinct layout.destSafe _ _ (by unfold Program.limbCapacity; omega) shape (by omega)
    rw [tail.memory,highAddress,if_neg outside]
    exact scan.written j inside
  · rw [lowLength,tail.memory,highAddress,if_pos rfl]

structure BodyResult (s t : State) (numerator divisor remainder : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1171)
  quotient : t.getReg .x21=BitVec.ofNat 64 (limbValue numerator/limbValue divisor)
  count : t.getReg .x23=BitVec.ofNat 64 divisor.length
  valid : ValidLimbs remainder
  length : remainder.length=divisor.length+1
  value : limbValue remainder=limbValue numerator%limbValue divisor
  stored : DigitsFrom t (s.getReg .x10) 0 remainder
  stable : RawStable s t
  memory : ∀ address, OutsideSlot address (s.getReg .x10) → t.getMem address=s.getMem address

theorem run_estimateBody (s : State) (negative : Bool) (numerator divisor : List Nat) (estimate : Nat)
    (args : EstimateInputs s numerator divisor estimate)
    (numStored : Stores s (s.getReg .x17) negative numerator)
    (denStored : Stores s (s.getReg .x18) false divisor)
    (dPos : 0<divisor.length) (shape : divisor.length<256) (dValue : 0<limbValue divisor)
    (layout : FusedLayout (s.getReg .x17) (s.getReg .x18) (s.getReg .x10)) :
    ∃ finish steps cycles remainder, Runs Program.image s finish steps cycles ∧
      cycles≤30*divisor.length+23 ∧ BodyResult s finish numerator divisor remainder := by
  obtain ⟨rawState,steps,cycles,low,high,borrow,differenceRun,differenceCost,difference⟩ :=
    run_rawDifference s negative numerator divisor estimate args numStored denStored dPos shape layout
  have rBase : rawState.getReg .x10 = s.getReg .x10 := difference.existing _ (by simp)
  have dBase : rawState.getReg .x18 = s.getReg .x18 := difference.existing _ (by simp)
  have rSafe : SlotSafe (rawState.getReg .x10) := by rw [rBase]; exact layout.destSafe
  have dSafe : SlotSafe (rawState.getReg .x18) := by rw [dBase]; exact layout.rightSafe
  have apart : SlotsDisjoint (rawState.getReg .x18) (rawState.getReg .x10) := by
    rw [dBase,rBase]
    exact layout.rightApart
  have den : Stores rawState (rawState.getReg .x18) false divisor := by
    rw [dBase]
    apply stores_of_slot_memory s rawState _ false divisor denStored
    intro offset inside
    exact difference.memory _ (outside_of_disjoint layout.rightSafe layout.destSafe layout.rightApart offset inside)
  have rawValid : ValidLimbs (low++[high]) := by
    intro digit member
    rcases List.mem_append.mp member with lower | upper
    · exact difference.lowValid digit lower
    · simp only [List.mem_singleton] at upper
      exact upper ▸ difference.highValid
  have rawBound : limbValue (low++[high]) < limbBase^(divisor.length+1) := by
    simpa only [List.length_append,List.length_singleton,difference.lowLength] using limbValue_lt_pow _ rawValid
  have dBound : limbValue divisor<limbBase^(divisor.length+1) :=
    (limbValue_lt_pow _ denStored.2.2.2.1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have correction := repair_scalar_difference (limbValue numerator) (limbValue divisor) estimate
    (limbValue (low++[high])) (limbBase^(divisor.length+1)) borrow dValue dBound rawBound
    difference.borrowValid difference.exactValue args.around.1 args.around.2
  have qPositive (nonzero : borrow≠0) : 0<estimate := by
    have one : borrow=1 := by have := difference.borrowValid; omega
    by_contra! none
    have qZero : estimate=0 := by omega
    have equality := difference.exactValue
    rw [one,qZero,Nat.zero_mul,Nat.add_zero,Nat.mul_one] at equality
    omega
  obtain ⟨finish,repairSteps,repairRun,repairCost,repaired⟩ :=
    run_adjustment rawState estimate borrow high low divisor difference.pc difference.quotient
      args.factorFits qPositive difference.count dPos shape difference.lowLength
      difference.lowValid denStored.2.2.2.1 difference.highValid difference.mask
      (by simpa only [rBase] using difference.lowStored)
      (by simpa only [rBase] using difference.highStored)
      (read_copy_at_start rawState _ false divisor den) dSafe rSafe apart
  obtain ⟨valid,len,num⟩ := add_repair_spec low divisor high difference.lowLength
    difference.lowValid denStored.2.2.2.1 difference.highValid
  refine ⟨finish,steps+repairSteps,cycles+repairSteps,AdjustedDigits low divisor high borrow,
    differenceRun.thenDo repairRun,by omega,repaired.pc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [repaired.estimate,correction.1]
  · exact (repaired.stable .x23 (by simp)).trans difference.count
  · by_cases zero : borrow=0 <;> simp [AdjustedDigits,zero] at *
    · exact rawValid
    · exact valid
  · by_cases zero : borrow=0
    · simp [AdjustedDigits,zero,difference.lowLength]
    · simpa [AdjustedDigits,zero,difference.lowLength] using len
  · by_cases zero : borrow=0
    · simpa [AdjustedDigits,zero] using correction.2
    · have corrected := correction.2
      rw [if_neg zero] at corrected
      simpa [AdjustedDigits,zero,difference.lowLength] using num.trans (by simpa [difference.lowLength] using corrected)
  · simpa only [rBase] using repaired.digits
  · intro reg member
    have m : reg∈[Reg.x2,.x10,.x16,.x17,.x18,.x19,.x20,.x23,.x24] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
      tauto
    exact (repaired.stable reg m).trans (difference.existing reg member)
  · intro address outside
    exact (repaired.memory address (by simpa only [rBase] using outside)).trans (difference.memory address outside)

end HermiteSVP.RiscvCandidate.QuotientEstimate
