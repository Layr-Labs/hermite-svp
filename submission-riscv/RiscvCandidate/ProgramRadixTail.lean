import RiscvCandidate.ProgramRadixCommon
import RiscvCandidate.ProgramEstimateMath

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift wordReadCount regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def terminalInstructions : List Instr :=
  [.ADD .x9 .x25 .x26,.SLTU .x26 .x22 .x9,.SUB .x7 .x22 .x9,.AND .x7 .x7 .x24,
    .SD .x30 .x7 16,.BEQ .x26 .x0 92]
private def terminalEnd (s : State) : State := terminalInstructions.foldl execInstrBr s
private def terminalBorrow (s : State) : Bool :=
  (s.getReg .x22).ult (s.getReg .x25+s.getReg .x26)

private theorem run_terminalInstructions (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1275))
    (safe : accessValid (s.getReg .x30+16) 8=true) :
    Runs Program.image s (terminalEnd s) 6 6 := by
  apply ProgramNormalize.run_path terminalInstructions [1275,1276,1277,1278,1279,1280] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [terminalInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    apply ordinary_store
    simpa [terminalInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12] using safe
  · intro i; fin_cases i <;> rfl

structure TerminalResult (s t : State) (high carry borrow : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if (subLimb high carry borrow).2=0 then 1303 else 1281))
  borrowed : t.getReg .x26=BitVec.ofNat 64 (subLimb high carry borrow).2
  keep : ∀ reg, reg≠.x7 → reg≠.x9 → reg≠.x26 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address =
    if address=s.getReg .x30+16 then BitVec.ofNat 64 (subLimb high carry borrow).1 else s.getMem address

theorem run_terminalDigit (s : State) (high carry borrow : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1275))
    (value : s.getReg .x22=BitVec.ofNat 64 high) (cWord : s.getReg .x25=BitVec.ofNat 64 carry)
    (bWord : s.getReg .x26=BitVec.ofNat 64 borrow) (mask : s.getReg .x24=4294967295#64)
    (hBound : high<limbBase) (cBound : carry<limbBase) (bBound : borrow<2)
    (safe : accessValid (s.getReg .x30+16) 8=true) :
    ∃ t, Runs Program.image s t 6 6 ∧ TerminalResult s t high carry borrow := by
  have highNat := wordNat (hBound.trans (by decide : limbBase<2^64))
  have carryNat := wordNat (cBound.trans (by decide : limbBase<2^64))
  have borrowNat := wordNat (bBound.trans (by decide : (2:Nat)<2^64))
  obtain ⟨word,flag⟩ := subLimb_word_exact (BitVec.ofNat 64 high) (BitVec.ofNat 64 carry)
    (BitVec.ofNat 64 borrow) (by rwa [highNat]) (by rwa [carryNat]) (by rwa [borrowNat])
  rw [highNat,carryNat,borrowNat] at word flag
  have flagExact : (if terminalBorrow s then 1 else 0 : Nat)=(subLimb high carry borrow).2 := by
    unfold terminalBorrow
    rw [value,cWord,bWord]
    exact flag
  have digitExact : (s.getReg .x22-(s.getReg .x25+s.getReg .x26)) &&& s.getReg .x24 =
      BitVec.ofNat 64 (subLimb high carry borrow).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [value,cWord,bWord,mask,LeafShift.shiftWordMask,word]
    symm
    exact wordNat ((subLimb_correct high carry borrow hBound cBound bBound).1.trans
      (by decide : limbBase<2^64))
  have run := run_terminalInstructions s pc safe
  refine ⟨_,run,?_,?_,?_,?_⟩
  · cases h : terminalBorrow s <;> simp [terminalBorrow] at h <;>
      simp [terminalEnd,terminalInstructions,execInstrBr,pcSet,pc,regSetMem,regSetReg,
        MachineState.getReg_setPC,regZero,beq_iff_eq,signExtend13,terminalBorrow,h,← flagExact]
  · rw [← flagExact]
    cases h : terminalBorrow s <;> simp [terminalBorrow] at h <;>
      simp [terminalEnd,terminalInstructions,execInstrBr,regSetMem,regSetReg,
        MachineState.getReg_setPC,regZero,beq_iff_eq,terminalBorrow,h]
  · intro reg h7 h9 h26
    cases h : terminalBorrow s <;> simp [terminalBorrow] at h <;>
      simp [terminalEnd,terminalInstructions,execInstrBr,regSetMem,regSetReg,
        MachineState.getReg_setPC,regZero,beq_iff_eq,terminalBorrow,h,h7,h9,h26]
  · intro address
    cases h : terminalBorrow s <;> simp [terminalBorrow] at h <;>
      simp [terminalEnd,terminalInstructions,execInstrBr,regSetMem,regSetReg,
        MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
        regZero,memSetMem,beq_iff_eq,terminalBorrow,h,digitExact,signExtend12]

private def correctionSetupInstructions : List Instr :=
  [.ADDI .x21 .x21 (-1),.ADDI .x29 .x18 0,.ADDI .x30 .x27 0,.ADDI .x31 .x23 0,.ADDI .x25 .x0 0]
private def correctionSetupEnd (s : State) : State := correctionSetupInstructions.foldl execInstrBr s

structure CorrectionSetupResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1286)
  estimate : t.getReg .x21=s.getReg .x21-1#64
  divisor : t.getReg .x29=s.getReg .x18
  output : t.getReg .x30=s.getReg .x27
  remaining : t.getReg .x31=s.getReg .x23
  carry : t.getReg .x25=0#64
  stable : ∀ reg, reg≠.x21 → reg≠.x29 → reg≠.x30 → reg≠.x31 → reg≠.x25 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_correctionSetup (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1281)) :
    ∃ t, Runs Program.image s t 5 5 ∧ CorrectionSetupResult s t := by
  have run : Runs Program.image s (correctionSetupEnd s) 5 5 := by
    apply ProgramNormalize.run_path correctionSetupInstructions [1281,1282,1283,1284,1285] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [correctionSetupInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,pcSet,pc]
  · simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,MachineState.getReg_setPC,
      regSetReg,signExtend12,BitVec.sub_eq_add_neg]
  · simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12]
  · simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12]
  · simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12]
  · simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
  · intro reg h21 h29 h30 h31 h25
    simp [correctionSetupEnd,correctionSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h21,h29,h30,h31,h25]
  · intro address; rfl

private def addBackArithmetic : List Instr :=
  [.LD .x7 .x30 16,.LD .x8 .x29 16,.ADD .x7 .x7 .x8,.ADD .x7 .x7 .x25,
    .SRLI .x25 .x7 32,.AND .x7 .x7 .x24]
private def addBackEnd (s : State) : State := addBackArithmetic.foldl execInstrBr s

private theorem run_addBackArithmetic (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1286))
    (left : accessValid (s.getReg .x30+16) 8=true) (right : accessValid (s.getReg .x29+16) 8=true) :
    Runs Program.image s (addBackEnd s) 6 6 := by
  apply ProgramNormalize.run_path addBackArithmetic [1286,1287,1288,1289,1290,1291] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [addBackArithmetic,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ordinary_load s .x7 .x30 16 (by simpa [signExtend12] using left)
    · apply ordinary_load
      simpa [addBackArithmetic,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using right
    · rfl
    · rfl
    · rfl
    · rfl
  · intro i; fin_cases i <;> rfl

private def addBackTotal (s : State) : Word :=
  s.getMem (s.getReg .x30+16)+s.getMem (s.getReg .x29+16)+s.getReg .x25

structure AddBackArithmeticResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1292)
  carry : t.getReg .x25=addBackTotal s >>> (32:Nat)
  digit : t.getReg .x7=addBackTotal s &&& s.getReg .x24
  stable : ∀ reg, reg≠.x7 → reg≠.x8 → reg≠.x25 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

private theorem run_addBackCalc (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1286))
    (left : accessValid (s.getReg .x30+16) 8=true) (right : accessValid (s.getReg .x29+16) 8=true) :
    ∃ t, Runs Program.image s t 6 6 ∧ AddBackArithmeticResult s t := by
  refine ⟨_,run_addBackArithmetic s pc left right,?_,?_,?_,?_,?_⟩
  · simp [addBackEnd,addBackArithmetic,execInstrBr,pcSet,pc]
  · simp [addBackEnd,addBackArithmetic,addBackTotal,execInstrBr,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,regSetReg,signExtend12]
  · simp [addBackEnd,addBackArithmetic,addBackTotal,execInstrBr,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,regSetReg,signExtend12]
  · intro reg h7 h8 h25
    simp [addBackEnd,addBackArithmetic,execInstrBr,MachineState.getReg_setPC,regSetReg,h7,h8,h25]
  · intro address; rfl

private def addBackWrite : List Instr :=
  [.SD .x30 .x7 16,.ADDI .x29 .x29 8,.ADDI .x30 .x30 8,.ADDI .x31 .x31 (-1),.BNE .x31 .x0 (-40)]
private def addBackWriteEnd (s : State) : State := addBackWrite.foldl execInstrBr s

structure AddBackWriteResult (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if s.getReg .x31=1#64 then 1297 else 1286))
  divisor : t.getReg .x29=s.getReg .x29+8#64
  output : t.getReg .x30=s.getReg .x30+8#64
  counter : t.getReg .x31=s.getReg .x31-1#64
  stable : ∀ reg, reg≠.x29 → reg≠.x30 → reg≠.x31 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=if addr=s.getReg .x30+16 then s.getReg .x7 else s.getMem addr

private theorem run_addBackWrite (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1292))
    (safe : accessValid (s.getReg .x30+16) 8=true) :
    ∃ t, Runs Program.image s t 5 5 ∧ AddBackWriteResult s t := by
  have run : Runs Program.image s (addBackWriteEnd s) 5 5 := by
    apply ProgramNormalize.run_path addBackWrite [1292,1293,1294,1295,1296] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [addBackWrite,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> first | exact ordinary_store s .x30 .x7 16 (by simpa [signExtend12] using safe) | rfl
    · intro i; fin_cases i <;> rfl
  have dec : signExtend12 4095#12 = 18446744073709551615#64 := by decide
  have counter : s.getReg .x31+18446744073709551615#64=0#64 ↔ s.getReg .x31=1#64 := by
    rw [← (show 1#64+18446744073709551615#64=0#64 by decide),BitVec.add_left_inj]
  refine ⟨_,run,?_,?_,?_,?_,?_,?_⟩
  all_goals
    by_cases done : s.getReg .x31=1#64 <;>
      simp [addBackWriteEnd,addBackWrite,execInstrBr,regSetMem,regSetReg,regZero,pcSet,pc,
        MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,memSetMem,
        signExtend12,signExtend13,BitVec.sub_eq_add_neg,bne_iff_ne,dec,counter,done]
  all_goals intro reg h29 h30 h31; simp [h29,h30,h31]

theorem split_sum_word (total : Nat) (fits : total<2^64) :
    BitVec.ofNat 64 total &&& 4294967295#64 = BitVec.ofNat 64 (total%limbBase) ∧
    BitVec.ofNat 64 total >>> (32:Nat) = BitVec.ofNat 64 (total/limbBase) := by
  have pos : 0<limbBase := by decide
  have low : total%limbBase<2^64 := (Nat.mod_lt _ pos).trans (by decide : limbBase<2^64)
  have high : total/limbBase<2^64 := (Nat.div_le_self _ _).trans_lt fits
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [LeafShift.shiftWordMask,lowLimb32_toNat,wordNat fits,wordNat low]
  · rw [BitVec.toNat_ushiftRight,wordNat fits,wordNat high,Nat.shiftRight_eq_div_pow,limbBase]

structure AddBackDigitResult (s t : State) (left right carry : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if s.getReg .x31=1#64 then 1297 else 1286))
  divisorPointer : t.getReg .x29=s.getReg .x29+8#64
  outputPointer : t.getReg .x30=s.getReg .x30+8#64
  counter : t.getReg .x31=s.getReg .x31-1#64
  carryOut : t.getReg .x25=BitVec.ofNat 64 ((left+right+carry)/limbBase)
  stable : ∀ reg, reg≠.x7 → reg≠.x8 → reg≠.x25 → reg≠.x29 → reg≠.x30 → reg≠.x31 →
    t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=if addr=s.getReg .x30+16 then BitVec.ofNat 64 ((left+right+carry)%limbBase)
    else s.getMem addr

theorem run_addBackDigit (s : State) (left right carry : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1286))
    (leftWord : s.getMem (s.getReg .x30+16)=BitVec.ofNat 64 left)
    (rightWord : s.getMem (s.getReg .x29+16)=BitVec.ofNat 64 right)
    (carryWord : s.getReg .x25=BitVec.ofNat 64 carry) (mask : s.getReg .x24=4294967295#64)
    (leftFits : left<limbBase) (rightFits : right<limbBase) (carryFits : carry<2)
    (leftSafe : accessValid (s.getReg .x30+16) 8=true) (rightSafe : accessValid (s.getReg .x29+16) 8=true) :
    ∃ t, Runs Program.image s t 11 11 ∧ AddBackDigitResult s t left right carry := by
  obtain ⟨calculated,calcRun,arith⟩ := run_addBackCalc s pc leftSafe rightSafe
  have fits : left+right+carry<2^64 := by
    unfold limbBase at leftFits rightFits
    omega
  obtain ⟨low,high⟩ := split_sum_word _ fits
  have total : addBackTotal s = BitVec.ofNat 64 (left+right+carry) := by
    unfold addBackTotal
    rw [leftWord,rightWord,carryWord,← BitVec.ofNat_add,← BitVec.ofNat_add]
  have safe : accessValid (calculated.getReg .x30+16) 8=true := by
    rw [arith.stable _ (by decide) (by decide) (by decide)]
    exact leftSafe
  obtain ⟨finish,writeRun,write⟩ := run_addBackWrite calculated arith.pc safe
  refine ⟨finish,calcRun.thenDo writeRun,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [write.pc,arith.stable _ (by decide) (by decide) (by decide)]
  · rw [write.divisor,arith.stable _ (by decide) (by decide) (by decide)]
  · rw [write.output,arith.stable _ (by decide) (by decide) (by decide)]
  · rw [write.counter,arith.stable _ (by decide) (by decide) (by decide)]
  · rw [write.stable .x25 (by decide) (by decide) (by decide),arith.carry,total,high]
  · intro reg r7 r8 r25 r29 r30 r31
    exact (write.stable reg r29 r30 r31).trans (arith.stable reg r7 r8 r25)
  · intro addr
    rw [write.memory,arith.stable .x30 (by decide) (by decide) (by decide),arith.memory,arith.digit,total,mask,low]

structure CorrectionPosition (s : State) (source dest : Word) (right left : List Nat)
    (start sourceStart carry : Nat) : Prop where
  pc : s.pc=BitVec.ofNat 64 (4096+4*(if left.length=0 then 1297 else 1286))
  divisor : s.getReg .x29=wordAddress source (8*sourceStart)
  output : s.getReg .x30=wordAddress dest (8*start)
  remaining : s.getReg .x31=BitVec.ofNat 64 left.length
  carryReg : s.getReg .x25=BitVec.ofNat 64 carry
  mask : s.getReg .x24=4294967295#64
  leftDigits : DigitsFrom s dest start left
  rightDigits : DigitsFrom s source sourceStart right

structure CorrectionScanResult (s t : State) (dest : Word) (left right : List Nat) (start carry : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1297)
  output : t.getReg .x30=wordAddress dest (8*(start+left.length))
  carryReg : t.getReg .x25=BitVec.ofNat 64 (addLimbs left right carry).2
  written : DigitsFrom t dest start (addLimbs left right carry).1
  stable : FusedStable s t
  memory : ∀ address, (∀ j < left.length, address≠limbAddress dest (start+j)) →
    t.getMem address=s.getMem address

theorem run_correctionScan (s : State) (source dest : Word) (left right : List Nat)
    (start sourceStart carry : Nat) (same : left.length=right.length) (capacity : start+left.length≤256) (sourceRoom : sourceStart+right.length≤256)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right) (carryFits : carry<2)
    (srcSafe : SlotSafe source) (destSafe : SlotSafe dest) (apart : SlotsDisjoint source dest)
    (pos : CorrectionPosition s source dest right left start sourceStart carry) :
    ∃ t, Runs Program.image s t (11*left.length) (11*left.length) ∧
      CorrectionScanResult s t dest left right start carry := by
  induction left generalizing s right start sourceStart carry with
  | nil =>
    refine ⟨s,Runs.zero _ _,?_,?_,pos.carryReg,?_,fun _ _ => rfl,fun _ _ => rfl⟩
    · simpa using pos.pc
    · simpa using pos.output
    · intro j inside
      simp [addLimbs] at inside
  | cons a left ih =>
    cases right with
    | nil => simp at same
    | cons b right =>
      have index : start < 256 := by
        simp only [List.length_cons] at capacity
        omega
      have aFits := leftValid a (by simp)
      have bFits := rightValid b (by simp)
      have tailLeft : ValidLimbs left := fun d h => leftValid d (by simp [h])
      have tailRight : ValidLimbs right := fun d h => rightValid d (by simp [h])
      let total := a+b+carry
      have newCarry := (addLimb_correct a b carry aFits bFits carryFits).2.1
      have output : s.getReg .x30+16=limbAddress dest start := by rw [pos.output,pointer_limb]
      have input : s.getReg .x29+16=limbAddress source sourceStart := by rw [pos.divisor,pointer_limb]
      have aValue : s.getMem (s.getReg .x30+16)=BitVec.ofNat 64 a := by
        rw [output]
        simpa using pos.leftDigits 0 (by simp)
      have bValue : s.getMem (s.getReg .x29+16)=BitVec.ofNat 64 b := by
        rw [input]
        simpa using pos.rightDigits 0 (by simp)
      obtain ⟨next,digitRun,step⟩ := run_addBackDigit s a b carry
        (by simpa using pos.pc) aValue bValue pos.carryReg pos.mask aFits bFits carryFits
        (by rw [output]; exact slotLimb_access destSafe _ index)
        (by rw [input]; exact slotLimb_access srcSafe _ (by change sourceStart<256; simp at sourceRoom; omega))
      have held : FusedStable s next := by
        intro reg member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact step.stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have memory (address : Word) (outside : address ≠ limbAddress dest start) :
          next.getMem address=s.getMem address := by rw [step.memory,output,if_neg outside]
      have nextCapacity : start+left.length+1 ≤ 256 := by
        simpa only [List.length_cons,Nat.add_assoc] using capacity
      have remaining : left.length≤255 := by omega
      have tailCounts : left.length=right.length := by simpa using same
      have rightCapacity : sourceStart+right.length+1 ≤ 256 := by omega
      have countTest : s.getReg .x31=1#64 ↔ left.length=0 := by
        rw [pos.remaining]
        constructor
        · intro eq
          have value := congrArg BitVec.toNat eq
          have fits : (a::left).length < 2^64 := by simp; omega
          rw [wordNat fits] at value
          change left.length+1=1 at value
          omega
        · intro empty
          change BitVec.ofNat 64 (left.length+1)=1#64
          rw [empty]
      have position : CorrectionPosition next source dest right left (start+1) (sourceStart+1) (total/limbBase) := by
        refine ⟨?_,?_,?_,?_,step.carryOut,(held .x24 (by simp)).trans pos.mask,?_,?_⟩
        · rw [step.pc]
          by_cases empty : left.length=0
          · simp [empty,countTest.mpr empty]
          · have different : s.getReg .x31≠1#64 := fun eq => empty (countTest.mp eq)
            simp [empty,different]
        · rw [step.divisorPointer,pos.divisor,pointer_next]
        · rw [step.outputPointer,pos.output,pointer_next]
        · rw [step.counter,pos.remaining]
          exact wordSub (by simp) (by simp; omega)
        · intro j inside
          have separate : limbAddress dest (start+1+j) ≠ limbAddress dest start :=
            slotLimb_distinct destSafe _ _ (by unfold Program.limbCapacity; omega) index (by omega)
          rw [memory _ separate]
          simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using
            pos.leftDigits (j+1) (by simp; omega)
        · intro i inside
          have separate : limbAddress source (sourceStart+1+i)≠limbAddress dest start :=
            wordAddress_separate srcSafe destSafe apart (16+8*(sourceStart+1+i)) (16+8*start)
              (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)
          rw [memory _ separate]
          simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using
            pos.rightDigits (i+1) (by simp; omega)
      obtain ⟨finish,tailRun,rest⟩ := ih next right (start+1) (sourceStart+1) (total/limbBase)
        tailCounts (by omega) (by omega) tailLeft tailRight newCarry position
      refine ⟨finish,?_,rest.pc,?_,rest.carryReg,?_,held.trans rest.stable,?_⟩
      · simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm] using digitRun.thenDo tailRun
      · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 left.length] using rest.output
      · change DigitsFrom finish dest start
          (total%limbBase :: (addLimbs left right (total/limbBase)).1)
        intro i inside
        cases i
        · have keep (j : Nat) (less : j < left.length) :
            limbAddress dest start ≠ limbAddress dest (start+1+j) :=
              slotLimb_distinct destSafe _ _ index (by unfold Program.limbCapacity; omega) (by omega)
          have written : next.getMem (limbAddress dest start)=BitVec.ofNat 64 (total%limbBase) := by
            rw [step.memory,output,if_pos rfl]
          simpa using (rest.memory _ keep).trans written
        · rename_i j
          have bound : j<(addLimbs left right (total/limbBase)).1.length := by
            simpa using inside
          simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using rest.written j bound
      · intro address outside
        have first : address ≠ limbAddress dest start := by simpa using outside 0 (by simp)
        have later (j : Nat) (less : j < left.length) :
            address ≠ limbAddress dest (start+1+j) := by
          simpa only [Nat.add_assoc,Nat.add_comm 1 j] using outside (j+1) (by simp; omega)
        exact (rest.memory address later).trans (memory address first)

theorem digits_append_high {s : State} {base : Word} {low : List Nat} {high : Nat}
    (lower : DigitsFrom s base 0 low)
    (upper : s.getMem (limbAddress base low.length)=BitVec.ofNat 64 high) :
    DigitsFrom s base 0 (low++[high]) := by
  intro i inside
  by_cases ilow : i<low.length
  · rw [List.getElem?_append_left ilow]
    exact lower i ilow
  · have top : i=low.length := by simp at inside; omega
    subst i
    simpa [List.getElem?_append_right] using upper

end HermiteSVP.RiscvCandidate.RadixDivision
