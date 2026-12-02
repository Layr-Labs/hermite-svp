import RiscvCandidate.ProgramEstimateFinish
import RiscvCandidate.ProgramEstimateGuard
import RiscvCandidate.ProgramEstimatePrefixMath

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (remainderAddress LoopLayout numerator_length_from_quotient)
open ProgramDivSeed (wordNat pcSet regSetReg)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def EstimateStable (s t : State) : Prop :=
  ∀ reg ∈ [Reg.x1,.x2,.x10,.x16,.x17,.x18,.x19,.x20], t.getReg reg=s.getReg reg

theorem EstimateStable.trans {s t u : State} (a : EstimateStable s t) (b : EstimateStable t u) :
    EstimateStable s u := fun reg member => (b reg member).trans (a reg member)

theorem run_estimateFallback (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1181)) :
    ∃ t, Runs Program.image s t 1 1 ∧ t.pc=BitVec.ofNat 64 (4096+4*930) ∧
      (∀ reg, t.getReg reg=s.getReg reg) ∧ (∀ address, t.getMem address=s.getMem address) := by
  let i := Instr.JAL .x0 (-1004)
  let t := execInstrBr s i
  have run : Runs Program.image s t 1 1 := by
    apply ProgramNormalize.run_path [i] [1181] s rfl
    · intro index; fin_cases index; rfl
    · intro index; fin_cases index; simpa using pc
    · intro index; fin_cases index; decide
    · intro index; fin_cases index; rfl
    · intro index; fin_cases index; rfl
  exact ⟨t,run,by simp [t,i,execInstrBr,pcSet,pc,signExtend21],
    fun reg => by simp [t,i,execInstrBr,regSetReg,MachineState.getReg_setPC],
    fun addr => by simp [t,i,execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg]⟩

private theorem estimate_around (n d scale : Nat) (scalePos : 0<scale) (denPos : 0<d)
    (low : 2^31≤d/scale) (guard : (n/scale)/(d/scale)<2^31) :
    n/d≤(n/scale)/(d/scale) ∧ (n/scale)/(d/scale)≤n/d+1 := by
  have bPos : 0<d/scale := by omega
  have lower : n/d≤(n/scale)/(d/scale) := by
    apply (Nat.le_div_iff_mul_le bPos).mpr
    apply (Nat.le_div_iff_mul_le scalePos).mpr
    rw [Nat.mul_assoc]
    have den : d/scale*scale≤d := by simpa [Nat.mul_comm] using Nat.mul_div_le d scale
    have num : n/d*d≤n := by simpa [Nat.mul_comm] using Nat.mul_div_le n d
    exact (Nat.mul_le_mul_left (n/d) den).trans num
  exact quotient_estimate_single_correction scale n d scalePos denPos (by omega)

private theorem no_prefix_overflow {s : State} (extra : Bool) (upper middle lower shift : Nat)
    (high : extraWord s extra=BitVec.ofNat 64 upper)
    (shiftWord : s.getReg .x9=BitVec.ofNat 64 (32-shift))
    (upperFit : upper<2^32) (middleFit : middle<2^32) (lowerFit : lower<2^32)
    (shiftFit : shift≤31) :
    ¬rejectsOverflow s extra ↔
      (2^32*upper+middle)*2^shift+lower/2^(32-shift)<2^64 := by
  have small : 32-shift<64 := by omega
  have upperRoom : upper<2^64 := upperFit.trans (by decide)
  rw [normalized_word_fits _ _ _ _ (by omega) middleFit lowerFit]
  simp only [rejectsOverflow,not_not,high,shiftWord,wordNat (show 32-shift<2^64 by omega),
    Nat.mod_eq_of_lt small]
  constructor
  · intro zero
    have value := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ushiftRight,wordNat upperRoom,Nat.shiftRight_eq_div_pow] at value
    rcases Nat.div_eq_zero_iff.mp value with impossible | below
    · exact ((Nat.two_pow_pos _).ne' impossible).elim
    · exact below
  · intro below
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,wordNat upperRoom,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt below]
    rfl

structure DivPrefix (s t : State) (digits : List Nat) (shift scale b : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1104)
  shiftWord : t.getReg .x11=BitVec.ofNat 64 shift
  opposite : t.getReg .x9=BitVec.ofNat 64 (32-shift)
  shiftFit : shift≤31
  scaleValue : scale=2^(32*(digits.length-2)+(32-shift))
  count : t.getReg .x23=BitVec.ofNat 64 digits.length
  offset : t.getReg .x7=BitVec.ofNat 64 (8*(digits.length-2))
  numCount : t.getReg .x6=s.getReg .x6
  divisor : t.getReg .x12=BitVec.ofNat 64 b
  exactValue : b=limbValue digits/scale
  low : 2^31≤b
  high : b<2^32
  stable : EstimateStable s t
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_divPrefix (s : State) (digits : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1072))
    (count : s.getReg .x5=BitVec.ofNat 64 digits.length)
    (stored : Stores s (s.getReg .x18) false digits) (width : 2≤digits.length)
    (safe : SlotSafe (s.getReg .x18)) :
    ∃ t steps shift scale b, Runs Program.image s t steps steps ∧
      steps≤32 ∧ DivPrefix s t digits shift scale b := by
  let k := digits.length-2
  let top := digits[k+1]?.getD 0
  let low := digits[k]?.getD 0
  have lower : k<digits.length := by dsimp [k]; omega
  have index : k+1=digits.length-1 := by dsimp [k]; omega
  have padded : digits[k+2]?.getD 0=0 := by
    rw [List.getElem?_eq_none (by dsimp [k]; omega)]
    rfl
  have valid := stored.2.2.2.1
  have topFit : top<2^32 := optionalLimb_valid digits (k+1) valid
  have lowFit : low<2^32 := optionalLimb_valid digits k valid
  have positive : 0<top := by
    dsimp [top]
    rw [index]
    exact canonical_top_positive digits (by intro h; simp [h] at width) stored.2.2.2.2.2.1
  obtain ⟨loaded,loadRun,l⟩ := run_leadingLoad s digits.length pc count width stored.2.2.1 safe
  have hi : loaded.getReg .x12=BitVec.ofNat 64 top := by
    rw [l.high,← index]
    exact read_present_digit s _ false digits stored (k+1) (by omega)
  have lo : loaded.getReg .x27=BitVec.ofNat 64 low :=
    l.low.trans (read_present_digit s _ false digits stored k lower)
  obtain ⟨normalized,n,normRun,nCost,m⟩ :=
    run_normalizeTop loaded top l.pc l.unit l.shift hi positive topFit
  let shift := (normalizeLeadingDigit top).1
  let high := (normalizeLeadingDigit top).2
  let scale := (2:Nat)^(32*k+(32-shift))
  let b := high+low/2^(32-shift)
  have spec := normalizeLeadingDigit_spec top positive topFit
  have shiftFit : shift≤31 := spec.1
  obtain ⟨t,combineRun,c⟩ := run_divisorPrefix normalized shift high low m.pc m.shift m.topWord
    ((m.stable .x27 (by decide) (by decide) (by decide)).trans lo) shiftFit lowFit
  have bounded := normalized_divisor_digit_bounds top low positive topFit lowFit
  have exactValue : b=limbValue digits/scale := by
    have eq := prefix_digits_value digits k shift (by omega) (by dsimp [k]; omega)
      (by omega) valid
    rw [padded] at eq
    simpa [b,high,scale,spec.2.2.2,top,low] using eq.symm
  refine ⟨t,_,shift,scale,b,(loadRun.thenDo normRun).thenDo combineRun,by omega,
    c.pc,c.stable .x11 (by decide) (by decide) (by decide) |>.trans m.shift,c.oppositeShift,
    shiftFit,rfl,?_,?_,?_,c.prefixWord,exactValue,bounded.1,bounded.2,?_,?_⟩
  · rw [c.stable .x23 (by decide) (by decide) (by decide),
      m.stable .x23 (by decide) (by decide) (by decide),l.divisorLength]
  · rw [c.stable .x7 (by decide) (by decide) (by decide),
      m.stable .x7 (by decide) (by decide) (by decide),l.offset]
  · rw [c.stable .x6 (by decide) (by decide) (by decide),
      m.stable .x6 (by decide) (by decide) (by decide),
      l.stable .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro reg member
    have different : ∀ other ∈ [Reg.x9,.x27,.x12,.x11,.x23,.x7,.x8,.x13], reg≠other := by
      intro other otherMember
      fin_cases member <;> fin_cases otherMember <;> decide
    rw [c.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide)),
      m.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide)),
      l.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide))
        (different _ (by decide)) (different _ (by decide)) (different _ (by decide)) (different _ (by decide))]
  · intro address
    rw [c.memory,m.memory,l.memory]

private theorem selectAddress (base : Word) (k offset : Nat) :
    base+BitVec.ofNat 64 (8*k)+BitVec.ofNat 64 (16+8*offset)=limbAddress base (k+offset) := by
  unfold limbAddress
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2
  omega

structure NumPrefixDigits (s t : State) (source : State) (extra : Bool) (upper middle low : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if rejectsOverflow source extra then 1181 else 1112))
  highWord : t.getReg .x22=BitVec.ofNat 64 upper
  middleWord : t.getReg .x14=BitVec.ofNat 64 middle
  lowWord : t.getReg .x13=BitVec.ofNat 64 low
  stable : ∀ reg, reg≠.x8 → reg≠.x13 → reg≠.x14 → reg≠.x22 → reg≠.x15 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_numPrefixDigits (s : State) (negative : Bool) (numerator : List Nat)
    (d : Nat) (width : 2≤d) (lower : d≤numerator.length) (upper : numerator.length≤d+1)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1104))
    (count : s.getReg .x23=BitVec.ofNat 64 d)
    (numCount : s.getReg .x6=BitVec.ofNat 64 numerator.length)
    (offset : s.getReg .x7=BitVec.ofNat 64 (8*(d-2)))
    (stored : Stores s (s.getReg .x17) negative numerator)
    (safe : SlotSafe (s.getReg .x17)) :
    ∃ t steps extra, Runs Program.image s t steps steps ∧ steps≤8 ∧
      extraWord s extra=BitVec.ofNat 64 (numerator[d]?.getD 0) ∧
      NumPrefixDigits s t s extra (numerator[d]?.getD 0)
        (numerator[d-1]?.getD 0) (numerator[d-2]?.getD 0) := by
  let k := d-2
  let base := s.getReg .x17
  let extra := decide (numerator.length≠d)
  have room : numerator.length≤256 := stored.2.2.1
  have k1 : k+1=d-1 := by dsimp [k]; omega
  have k2 : k+2=d := by dsimp [k]; omega
  have lowAddress : base + s.getReg .x7 + 16=limbAddress base k := by
    rw [offset]; exact selectAddress base k 0
  have midAddress : base + s.getReg .x7 + 24=limbAddress base (d-1) := by
    rw [offset,← k1]; exact selectAddress base k 1
  have highAddress : base + s.getReg .x7 + 32=limbAddress base d := by
    rw [offset,← k2]; exact selectAddress base k 2
  have safeLow : accessValid (base+s.getReg .x7+16) 8=true := by
    rw [lowAddress]; exact slotLimb_access safe _ (by unfold Program.limbCapacity; dsimp [k]; omega)
  have safeMid : accessValid (base+s.getReg .x7+24) 8=true := by
    rw [midAddress]; exact slotLimb_access safe _ (by unfold Program.limbCapacity; omega)
  have safeHigh : extra=true → accessValid (base+s.getReg .x7+32) 8=true := by
    intro h
    have different : numerator.length≠d := of_decide_eq_true h
    rw [highAddress]; exact slotLimb_access safe d (by unfold Program.limbCapacity; omega)
  have difference : (s.getReg .x6≠s.getReg .x23) ↔ extra=true := by
    rw [numCount,count,word_neq_of_nat (by omega) (by omega)]
    simp [extra]
  obtain ⟨t,steps,run,cost,r⟩ := run_numeratorPrefixDigits s extra pc difference safeLow safeMid safeHigh
  have exactHigh : extraWord s extra=BitVec.ofNat 64 (numerator[d]?.getD 0) := by
    by_cases h : numerator.length=d
    · have no : extra=false := by simp [extra,h]
      rw [no,extraWord,if_neg (by decide),List.getElem?_eq_none (by omega)]
      rfl
    · have yes : extra=true := by simp [extra,h]
      rw [yes,extraWord,if_pos rfl,highAddress]
      exact read_present_digit s base negative numerator stored d (by omega)
  have lowRead := read_present_digit s base negative numerator stored k (by dsimp [k]; omega)
  have midRead := read_present_digit s base negative numerator stored (d-1) (by omega)
  refine ⟨t,steps,extra,run,cost,exactHigh,r.pc,r.high.trans exactHigh,?_,?_,r.stable,r.memory⟩
  · rw [r.middle,midAddress]; exact midRead
  · rw [r.low,lowAddress]; exact lowRead

def GuardedOutcome (t : State) (numerator divisor : List Nat) : Prop :=
  (∃ guess, EstimateInputs t numerator divisor guess) ∨
  (t.pc=BitVec.ofNat 64 (4096+4*1181) ∧
    ¬limbValue numerator/limbValue divisor≤2^30)

theorem run_guardedEstimate {original s : State} {numerator divisor : List Nat}
    (negative : Bool) {shift scale b : Nat}
    (prefixD : DivPrefix original s divisor shift scale b)
    (numCount : s.getReg .x6=BitVec.ofNat 64 numerator.length)
    (num : Stores s (s.getReg .x17) negative numerator)
    (nSafe : SlotSafe (s.getReg .x17))
    (width : 2≤divisor.length) (lower : divisor.length≤numerator.length)
    (upper : numerator.length≤divisor.length+1) (denPositive : 0<limbValue divisor) :
    ∃ t steps cycles, Runs Program.image s t steps cycles ∧ cycles≤20 ∧
      EstimateStable s t ∧ (∀ addr, t.getMem addr=s.getMem addr) ∧ GuardedOutcome t numerator divisor := by
  let d := divisor.length
  let k := d-2
  let high := numerator[d]?.getD 0
  let middle := numerator[d-1]?.getD 0
  let low := numerator[d-2]?.getD 0
  let a := limbValue numerator/scale
  have k1 : k+1=d-1 := by dsimp [k,d] at *; omega
  have k2 : k+2=d := by dsimp [k,d] at *; omega
  have kLen : k≤numerator.length := by dsimp [k,d] at *; omega
  have paddedLength : numerator.length≤k+3 := by dsimp [k,d] at *; omega
  have scalePos : 0<scale := by rw [prefixD.scaleValue]; exact Nat.two_pow_pos _
  have lowB : 2^31≤limbValue divisor/scale := prefixD.exactValue ▸ prefixD.low
  have highB : limbValue divisor/scale<2^32 := prefixD.exactValue ▸ prefixD.high
  have smallShift := prefixD.shiftFit
  have valid := num.2.2.2.1
  have aValue : a=(2^32*high+middle)*2^shift+low/2^(32-shift) := by
    have eq := prefix_digits_value numerator k shift kLen paddedLength (by omega) valid
    rw [k1,k2] at eq
    dsimp only [a]
    rw [prefixD.scaleValue]
    exact eq
  have caps := normalized_prefix_fits (limbValue numerator) (limbValue divisor) scale scalePos denPositive
  have guardSmall : limbValue numerator/limbValue divisor≤2^30 →
      a<2^64 ∧ a/b<2^31 := by
    intro h
    rw [prefixD.exactValue]
    exact caps h lowB highB
  obtain ⟨loaded,lSteps,extra,loadRun,lCost,loadExtra,l⟩ := run_numPrefixDigits s negative numerator d
    width lower upper prefixD.pc prefixD.count numCount prefixD.offset num nSafe
  have fits := no_prefix_overflow extra high middle low shift loadExtra prefixD.opposite
    (optionalLimb_valid numerator d valid) (optionalLimb_valid numerator (d-1) valid)
    (optionalLimb_valid numerator (d-2) valid) smallShift
  rw [← aValue] at fits
  have loadStable : EstimateStable s loaded := by
    intro reg member
    have different : ∀ other ∈ [Reg.x8,.x13,.x14,.x22,.x15], reg≠other := by
      intro other otherMember
      fin_cases member <;> fin_cases otherMember <;> decide
    exact l.stable reg (different _ (by decide)) (different _ (by decide)) (different _ (by decide))
      (different _ (by decide)) (different _ (by decide))
  by_cases overflow : rejectsOverflow s extra
  · refine ⟨loaded,_,_,loadRun,by omega,loadStable,l.memory,Or.inr ⟨?_,?_⟩⟩
    · simpa only [if_pos overflow] using l.pc
    · intro small; exact (fits.mpr (guardSmall small).1) overflow
  have atPack : loaded.pc=BitVec.ofNat 64 (4096+4*1112) := by
    simpa only [if_neg overflow] using l.pc
  obtain ⟨packed,packRun,p⟩ := run_numeratorPrefix loaded high middle low shift atPack smallShift
    (optionalLimb_valid numerator (d-2) valid)
    ((l.stable .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prefixD.shiftWord)
    ((l.stable .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans prefixD.opposite)
    l.highWord l.middleWord l.lowWord
  have aReg : packed.getReg .x15=BitVec.ofNat 64 a := by rw [aValue]; exact p.prefixWord
  have bReg : packed.getReg .x12=BitVec.ofNat 64 b := by
    rw [p.stable .x12 (by decide) (by decide),l.stable .x12 (by decide) (by decide) (by decide)
      (by decide) (by decide),prefixD.divisor]
  have bHigh := prefixD.high
  have bLow := prefixD.low
  obtain ⟨t,estimateRun,e⟩ := run_wordEstimate packed a b p.pc aReg bReg (fits.mp overflow) (by omega) (by omega)
  refine ⟨t,_,_,(loadRun.thenDo packRun).thenDo estimateRun,by omega,?_,?_,?_⟩
  · intro reg member
    have different : ∀ other ∈ [Reg.x21,.x13,.x15], reg≠other := by
      intro other otherMember
      fin_cases member <;> fin_cases otherMember <;> decide
    rw [e.stable reg (different _ (by decide)) (different _ (by decide)),
      p.stable reg (different _ (by decide)) (different _ (by decide)),loadStable reg member]
  · intro address; rw [e.memory,p.memory,l.memory]
  · by_cases smallGuess : a/b<2^31
    · refine Or.inl ⟨a/b,by simpa only [if_pos smallGuess] using e.pc,lower,upper,e.quotient,?_,?_,
        smallGuess.trans (by decide),?_⟩
      · rw [e.stable .x22 (by decide) (by decide),p.stable .x22 (by decide) (by decide)]
        exact l.highWord
      · rw [e.stable .x23 (by decide) (by decide),p.stable .x23 (by decide) (by decide),
          l.stable .x23 (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact prefixD.count
      · have guard : (limbValue numerator/scale)/(limbValue divisor/scale)<2^31 := by
          rwa [← prefixD.exactValue]
        exact (by simpa only [← prefixD.exactValue] using
          estimate_around (limbValue numerator) (limbValue divisor) scale scalePos denPositive lowB guard)
    · exact Or.inr ⟨by simpa only [if_neg smallGuess] using e.pc,fun small => smallGuess (guardSmall small).2⟩

def SelectOutcome (t : State) (numerator divisor : List Nat) : Prop :=
  (∃ guess, EstimateInputs t numerator divisor guess) ∨
  (t.pc=BitVec.ofNat 64 (4096+4*930) ∧
    (limbValue numerator/limbValue divisor≤2^30 → numerator.length<divisor.length))

theorem run_selectEstimate (s : State) (negative : Bool) (numerator divisor : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1068))
    (nreg : s.getReg .x20=BitVec.ofNat 64 (32*numerator.length))
    (dreg : s.getReg .x5=BitVec.ofNat 64 divisor.length)
    (num : Stores s (s.getReg .x17) negative numerator)
    (den : Stores s (s.getReg .x18) false divisor)
    (width : 2≤divisor.length) (positive : 0<limbValue divisor)
    (nSafe : SlotSafe (s.getReg .x17)) (dSafe : SlotSafe (s.getReg .x18)) :
    ∃ t steps cycles, Runs Program.image s t steps cycles ∧ cycles≤60 ∧
      EstimateStable s t ∧ (∀ addr, t.getMem addr=s.getMem addr) ∧ SelectOutcome t numerator divisor := by
  have nRoom : numerator.length≤256 := num.2.2.1
  have dRoom : divisor.length≤256 := den.2.2.1
  obtain ⟨checked,c,cRun,cCost,w⟩ :=
    run_widthGuard s numerator.length divisor.length pc nreg dreg nRoom dRoom
  have widthStable : EstimateStable s checked := by
    intro reg member
    exact w.regs reg (by fin_cases member <;> decide) (by fin_cases member <;> decide)
  have count : checked.getReg .x5=BitVec.ofNat 64 divisor.length :=
    (w.regs .x5 (by decide) (by decide)).trans dreg
  by_cases reject : numerator.length<divisor.length ∨ divisor.length+1<numerator.length
  · have jumpPC : checked.pc=BitVec.ofNat 64 (4096+4*1181) := by simpa only [if_pos reject] using w.pc
    obtain ⟨t,run,tPC,stable,memory⟩ := run_estimateFallback checked jumpPC
    refine ⟨t,_,_,cRun.thenDo run,by split at cCost <;> omega,
      widthStable.trans (fun reg _ => stable reg),fun addr => (memory addr).trans (w.memory addr),Or.inr ⟨tPC,?_⟩⟩
    intro small
    have upper := numerator_length_from_quotient numerator divisor 30 num.2.2.2.2.2.1 den.2.2.2.1 positive small
    omega
  have loadPC : checked.pc=BitVec.ofNat 64 (4096+4*1072) := by simpa only [if_neg reject] using w.pc
  have denChecked : Stores checked (checked.getReg .x18) false divisor := by
    rw [widthStable .x18 (by decide)]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ den w.memory
  obtain ⟨prepared,p,shift,scale,b,pRun,pCost,prep⟩ :=
    run_divPrefix checked divisor loadPC count denChecked width (by rwa [widthStable .x18 (by decide)])
  have prepStable := widthStable.trans prep.stable
  have prepMemory (addr : Word) : prepared.getMem addr=s.getMem addr :=
    (prep.memory addr).trans (w.memory addr)
  have numReady : Stores prepared (prepared.getReg .x17) negative numerator := by
    rw [prepStable .x17 (by decide)]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ num prepMemory
  have readyCount := prep.numCount.trans w.numLength
  obtain ⟨guarded,gSteps,gCycles,gRun,gCost,gStable,gMem,g⟩ :=
    run_guardedEstimate negative prep readyCount numReady (by rwa [prepStable .x17 (by decide)])
      width (by omega) (by omega) positive
  have allRun := (cRun.thenDo pRun).thenDo gRun
  have allStable := prepStable.trans gStable
  have allMemory (addr : Word) : guarded.getMem addr=s.getMem addr :=
    (gMem addr).trans (prepMemory addr)
  rcases g with success | ⟨guardPC,tooLarge⟩
  · exact ⟨guarded,_,_,allRun,by split at cCost <;> omega,allStable,allMemory,Or.inl success⟩
  · obtain ⟨t,run,tPC,stable,memory⟩ := run_estimateFallback guarded guardPC
    exact ⟨t,_,_,allRun.thenDo run,by split at cCost <;> omega,
      allStable.trans (fun reg _ => stable reg),fun addr => (memory addr).trans (allMemory addr),
      Or.inr ⟨tPC,fun small => (tooLarge small).elim⟩⟩

end HermiteSVP.RiscvCandidate.QuotientEstimate
