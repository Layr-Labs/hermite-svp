import RiscvCandidate.ProgramRadixCommon
import RiscvCandidate.ProgramEstimateMath
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift wordReadCount regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def readDigits : List Instr := [.LD .x7 .x28 16,.LD .x8 .x29 16]
private def readEnd (s : State) : State := readDigits.foldl execInstrBr s

private theorem run_reads (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1259))
    (left : accessValid (s.getReg .x28+16) 8 = true) (right : accessValid (s.getReg .x29+16) 8 = true) :
    Runs Program.image s (readEnd s) 2 2 := by
  apply ProgramNormalize.run_path readDigits [1259,1260] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [readDigits,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · exact ordinary_load s .x7 .x28 16 (by simpa [signExtend12] using left)
    · apply ordinary_load
      simpa [readDigits,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using right
  · intro i; fin_cases i <;> rfl

private def multiplyDigit (s : State) : State := execInstrBr s (.MUL .x9 .x8 .x21)

private theorem run_multiplyDigit (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1261)) :
    Runs Program.image s (multiplyDigit s) 1 4 :=
  Runs.ordinary (fetch_fast Program.image s 1261 _ (by decide) pc (by rfl)) (by rfl)

private def calculateInstructions : List Instr :=
  [.ADD .x9 .x9 .x25,.SRLI .x25 .x9 32,.AND .x9 .x9 .x24,.ADD .x9 .x9 .x26,
    .SLTU .x26 .x7 .x9,.SUB .x7 .x7 .x9,.AND .x7 .x7 .x24]

private def calculateEnd (s : State) : State := calculateInstructions.foldl execInstrBr s

private theorem run_subtractArithmetic (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1262)) :
    Runs Program.image s (calculateEnd s) 7 7 := by
  apply ProgramNormalize.run_path calculateInstructions [1262,1263,1264,1265,1266,1267,1268] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [calculateInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

private def operandWord (s : State) : Word := s.getReg .x9 + s.getReg .x25
private def differenceRight (s : State) : Word := (operandWord s &&& s.getReg .x24)+s.getReg .x26
private def tested (s : State) : Word :=
  if (s.getReg .x7).ult (differenceRight s) then 1#64 else 0#64

structure ArithmeticResult (s t : State) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1269)
  carry : t.getReg .x25 = operandWord s >>> (32:Nat)
  borrow : t.getReg .x26 = tested s
  digit : t.getReg .x7 = (s.getReg .x7-differenceRight s) &&& s.getReg .x24
  stable : ∀ reg, reg≠.x7 → reg≠.x9 → reg≠.x25 → reg≠.x26 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

private theorem calculate_fields (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1262)) :
    ArithmeticResult s (calculateEnd s) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [calculateEnd,calculateInstructions,execInstrBr,pcSet,pc]
  · simp [calculateEnd,calculateInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,operandWord]
  · simp [calculateEnd,calculateInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,
      operandWord,differenceRight,tested]
    rfl
  · simp [calculateEnd,calculateInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,operandWord,differenceRight]
  · intro reg h7 h9 h25 h26
    simp [calculateEnd,calculateInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h7,h9,h25,h26]
  · intro address; rfl

private theorem run_arithmetic (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1262)) :
    ∃ t, Runs Program.image s t 7 7 ∧ ArithmeticResult s t :=
  ⟨_,run_subtractArithmetic s pc,calculate_fields s pc⟩

private def writeInstructions : List Instr :=
  [.SD .x30 .x7 16,.ADDI .x28 .x28 8,.ADDI .x29 .x29 8,.ADDI .x30 .x30 8,.ADDI .x31 .x31 (-1),
    .BNE .x31 .x0 (-60)]

private def writeEnd (s : State) : State := writeInstructions.foldl execInstrBr s

private theorem run_storeDigit (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1269))
    (safe : accessValid (s.getReg .x30+16) 8=true) :
    Runs Program.image s (writeEnd s) 6 6 := by
  apply ProgramNormalize.run_path writeInstructions [1269,1270,1271,1272,1273,1274] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [writeInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first | exact ordinary_store s .x30 .x7 16 (by simpa [signExtend12] using safe) | rfl
  · intro i; fin_cases i <;> rfl

structure DigitWriteResult (s t : State) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(if s.getReg .x31=1#64 then 1275 else 1259))
  left : t.getReg .x28=s.getReg .x28+8#64
  right : t.getReg .x29=s.getReg .x29+8#64
  dest : t.getReg .x30=s.getReg .x30+8#64
  counter : t.getReg .x31=s.getReg .x31-1#64
  stable : ∀ reg, reg≠.x28 → reg≠.x29 → reg≠.x30 → reg≠.x31 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=if addr=s.getReg .x30+16 then s.getReg .x7 else s.getMem addr

private theorem write_fields (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1269)) :
    DigitWriteResult s (writeEnd s) := by
  have immediate : signExtend12 4095#12 = 18446744073709551615#64 := by decide
  have counter : s.getReg .x31+18446744073709551615#64=0#64 ↔ s.getReg .x31=1#64 := by
    rw [← (show 1#64+18446744073709551615#64=0#64 by decide),BitVec.add_left_inj]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,pcSet,pc,MachineState.getReg_setPC,regSetMem,
        regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend13]
  · by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,regSetReg,
        regZero,bne_iff_ne,immediate,counter,zero,signExtend12]
  · by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,regSetReg,
        regZero,bne_iff_ne,immediate,counter,zero,signExtend12]
  · by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,regSetReg,
        regZero,bne_iff_ne,immediate,counter,zero,signExtend12]
  · by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,regSetReg,
        regZero,bne_iff_ne,immediate,counter,zero,signExtend12,BitVec.sub_eq_add_neg]
  · intro reg h28 h29 h30 h31
    by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,regSetReg,
        regZero,bne_iff_ne,immediate,counter,zero,signExtend12,h28,h29,h30,h31]
  · intro address
    by_cases zero : s.getReg .x31=1#64 <;>
      simp [writeEnd,writeInstructions,execInstrBr,MachineState.getReg_setPC,MachineState.getMem_setPC,
        MachineState.getMem_setReg,memSetMem,regSetMem,regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend12]

private structure ReadProductResult (s t : State) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1262)
  left : t.getReg .x7 = s.getMem (s.getReg .x28+16)
  product : t.getReg .x9 = s.getMem (s.getReg .x29+16)*s.getReg .x21
  stable : ∀ reg, reg≠.x7 → reg≠.x8 → reg≠.x9 → t.getReg reg=s.getReg reg
  memory : ∀ address,t.getMem address=s.getMem address

private theorem run_readProduct (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1259))
    (left : accessValid (s.getReg .x28+16) 8 = true)
    (right : accessValid (s.getReg .x29+16) 8 = true) :
    ∃ t, Runs Program.image s t 3 6 ∧ ReadProductResult s t := by
  have nextPC : (readEnd s).pc=BitVec.ofNat 64 (4096+4*1261) := by
    simp [readEnd,readDigits,execInstrBr,pcSet,pc]
  refine ⟨_,(run_reads s pc left right).thenDo (run_multiplyDigit _ nextPC),?_,?_,?_,?_,?_⟩
  · simp [multiplyDigit,execInstrBr,pcSet,nextPC]
  · simp [multiplyDigit,readEnd,readDigits,execInstrBr,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,regSetReg,signExtend12]
  · simp [multiplyDigit,readEnd,readDigits,execInstrBr,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,regSetReg,signExtend12]
  · intro reg h7 h8 h9
    simp [multiplyDigit,readEnd,readDigits,execInstrBr,MachineState.getReg_setPC,regSetReg,h7,h8,h9]
  · intro address; rfl

private theorem run_write (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1269))
    (safe : accessValid (s.getReg .x30+16) 8=true) :
    ∃ t, Runs Program.image s t 6 6 ∧ DigitWriteResult s t :=
  ⟨_,run_storeDigit s pc safe,write_fields s pc⟩

structure FusedDigitResult (s t : State) (factor left right carry borrow : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(if s.getReg .x31=1#64 then 1275 else 1259))
  leftPointer : t.getReg .x28=s.getReg .x28+8#64
  rightPointer : t.getReg .x29=s.getReg .x29+8#64
  outputPointer : t.getReg .x30=s.getReg .x30+8#64
  counter : t.getReg .x31=s.getReg .x31-1#64
  carryOut : t.getReg .x25=BitVec.ofNat 64 ((factor*right+carry)/limbBase)
  borrowOut : t.getReg .x26=BitVec.ofNat 64 (subLimb left ((factor*right+carry)%limbBase) borrow).2
  stable : ∀ reg, reg≠.x7 → reg≠.x8 → reg≠.x9 → reg≠.x25 → reg≠.x26 →
    reg≠.x28 → reg≠.x29 → reg≠.x30 → reg≠.x31 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=
    if address=s.getReg .x30+16 then BitVec.ofNat 64 (subLimb left ((factor*right+carry)%limbBase) borrow).1
    else s.getMem address

theorem run_fusedDigit (s : State) (factor left right carry borrow : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1259))
    (factorReg : s.getReg .x21=BitVec.ofNat 64 factor)
    (factorFits : factor<limbBase) (leftFits : left<limbBase) (rightFits : right<limbBase)
    (carryReg : s.getReg .x25=BitVec.ofNat 64 carry) (carryFits : carry≤factor)
    (borrowReg : s.getReg .x26=BitVec.ofNat 64 borrow) (borrowFits : borrow<2)
    (mask : s.getReg .x24=4294967295#64)
    (leftWord : s.getMem (s.getReg .x28+16)=BitVec.ofNat 64 left)
    (rightWord : s.getMem (s.getReg .x29+16)=BitVec.ofNat 64 right)
    (leftSafe : accessValid (s.getReg .x28+16) 8=true)
    (rightSafe : accessValid (s.getReg .x29+16) 8=true)
    (outSafe : accessValid (s.getReg .x30+16) 8=true) :
    ∃ t, Runs Program.image s t 16 19 ∧ FusedDigitResult s t factor left right carry borrow := by
  obtain ⟨read,readRun,reads⟩ := run_readProduct s pc leftSafe rightSafe
  obtain ⟨computed,calcRun,arith⟩ := run_arithmetic read reads.pc
  have stable (reg : Reg) (r7 : reg≠.x7) (r8 : reg≠.x8) (r9 : reg≠.x9)
      (r25 : reg≠.x25) (r26 : reg≠.x26) : computed.getReg reg=s.getReg reg :=
    (arith.stable reg r7 r9 r25 r26).trans (reads.stable reg r7 r8 r9)
  have safe : accessValid (computed.getReg .x30+16) 8=true := by
    rw [stable .x30 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact outSafe
  obtain ⟨finish,writeRun,write⟩ := run_write computed arith.pc safe
  have product := scaled_product_word factor right carry factorFits rightFits carryFits
  let pLow := (factor*right+carry)%limbBase
  have lowBound : pLow<limbBase := Nat.mod_lt _ (by decide)
  have wordProduct : operandWord read =
      BitVec.ofNat 64 factor * BitVec.ofNat 64 right + BitVec.ofNat 64 carry := by
    unfold operandWord
    rw [reads.product,rightWord,factorReg,reads.stable .x25 (by decide) (by decide) (by decide),carryReg,
      BitVec.mul_comm (BitVec.ofNat 64 right)]
  have maskRead := (reads.stable .x24 (by decide) (by decide) (by decide)).trans mask
  have borrowRead := (reads.stable .x26 (by decide) (by decide) (by decide)).trans borrowReg
  have rightCalc : differenceRight read=BitVec.ofNat 64 pLow+BitVec.ofNat 64 borrow := by
    unfold differenceRight
    rw [wordProduct,maskRead,product.1,borrowRead]
  have leftCalc := reads.left.trans leftWord
  have leftNat := wordNat (leftFits.trans (by decide : limbBase<2^64))
  have lowNat := wordNat (lowBound.trans (by decide : limbBase<2^64))
  have borrowNat := wordNat (borrowFits.trans (by decide : (2:Nat)<2^64))
  obtain ⟨digit,bout⟩ := subLimb_word_exact (BitVec.ofNat 64 left) (BitVec.ofNat 64 pLow)
    (BitVec.ofNat 64 borrow) (by rwa [leftNat]) (by rwa [lowNat]) (by rwa [borrowNat])
  rw [leftNat,lowNat,borrowNat] at digit bout
  have limit := (subLimb_correct left pLow borrow leftFits lowBound borrowFits).1
  have digitWord : computed.getReg .x7=BitVec.ofNat 64 (subLimb left pLow borrow).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [arith.digit,leftCalc,rightCalc,maskRead,LeafShift.shiftWordMask,digit,
      wordNat (limit.trans (by decide : limbBase<2^64))]
  have borrowWord : computed.getReg .x26=BitVec.ofNat 64 (subLimb left pLow borrow).2 := by
    rw [arith.borrow,tested,leftCalc,rightCalc,← bout]
    split <;> rfl
  refine ⟨finish,(readRun.thenDo calcRun).thenDo writeRun,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [write.pc,stable .x31 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [write.left,stable .x28 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [write.right,stable .x29 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [write.dest,stable .x30 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [write.counter,stable .x31 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [write.stable .x25 (by decide) (by decide) (by decide) (by decide),arith.carry,wordProduct,product.2]
  · rw [write.stable .x26 (by decide) (by decide) (by decide) (by decide),borrowWord]
  · intro reg r7 r8 r9 r25 r26 r28 r29 r30 r31
    exact (write.stable reg r28 r29 r30 r31).trans (stable reg r7 r8 r9 r25 r26)
  · intro address
    rw [write.memory,stable .x30 (by decide) (by decide) (by decide) (by decide) (by decide),digitWord,
      arith.memory,reads.memory]

structure FusedLayout (leftBase rightBase destBase : Word) : Prop where
  leftSafe : SlotSafe leftBase
  rightSafe : SlotSafe rightBase
  destSafe : SlotSafe destBase
  leftApart : leftBase=destBase ∨ SlotsDisjoint leftBase destBase
  rightApart : SlotsDisjoint rightBase destBase

structure FusedPosition (s : State) (leftBase rightBase destBase : Word)
    (left right : List Nat) (start rightStart factor carry borrow : Nat) : Prop where
  pc : s.pc = BitVec.ofNat 64 (4096+4*(if left.length=0 then 1275 else 1259))
  leftPointer : s.getReg .x28=wordAddress leftBase (8*start)
  rightPointer : s.getReg .x29=wordAddress rightBase (8*rightStart)
  destPointer : s.getReg .x30=wordAddress destBase (8*start)
  counter : s.getReg .x31=BitVec.ofNat 64 left.length
  factorReg : s.getReg .x21=BitVec.ofNat 64 factor
  carryReg : s.getReg .x25=BitVec.ofNat 64 carry
  borrowReg : s.getReg .x26=BitVec.ofNat 64 borrow
  mask : s.getReg .x24=4294967295#64
  leftDigits : DigitsFrom s leftBase start left
  rightDigits : DigitsFrom s rightBase rightStart right

structure FusedScanResult (s t : State) (destBase : Word)
    (left right : List Nat) (start factor carry borrow : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1275)
  destPointer : t.getReg .x30=wordAddress destBase (8*(start+left.length))
  counter : t.getReg .x31=0#64
  carryReg : t.getReg .x25=BitVec.ofNat 64 (fusedScaleSub factor left right carry borrow).carry
  borrowReg : t.getReg .x26=BitVec.ofNat 64 (fusedScaleSub factor left right carry borrow).borrow
  written : DigitsFrom t destBase start (fusedScaleSub factor left right carry borrow).digits
  stable : FusedStable s t
  memory : ∀ address, (∀ j < left.length, address ≠ limbAddress destBase (start+j)) →
    t.getMem address=s.getMem address

theorem run_fusedScan (s : State) (leftBase rightBase destBase : Word)
    (left right : List Nat) (start rightStart factor carry borrow : Nat)
    (same : left.length=right.length) (capacity : start+left.length≤256) (rightRoom : rightStart+right.length≤256)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right)
    (factorFits : factor<limbBase) (carryFits : carry≤factor) (borrowFits : borrow<2)
    (layout : FusedLayout leftBase rightBase destBase)
    (pos : FusedPosition s leftBase rightBase destBase left right start rightStart factor carry borrow) :
    ∃ t, Runs Program.image s t (16*left.length) (19*left.length) ∧
      FusedScanResult s t destBase left right start factor carry borrow := by
  induction left generalizing s right start rightStart carry borrow with
  | nil =>
    refine ⟨s,Runs.zero _ _,?_,?_,?_,pos.carryReg,pos.borrowReg,?_,fun _ _ => rfl,fun _ _ => rfl⟩
    · simpa using pos.pc
    · simpa using pos.destPointer
    · exact pos.counter
    · intro i inside; simp [fusedScaleSub] at inside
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
      let product := factor*b+carry
      let digit := subLimb a (product%limbBase) borrow
      have nextProduct := scaled_product_bounds factor b carry factorFits bFits carryFits
      have nextBorrow := (subLimb_correct a (product%limbBase) borrow aFits
        (Nat.mod_lt _ (by decide : 0<limbBase)) borrowFits).2.1
      have inputA : s.getReg .x28+16=limbAddress leftBase start := by rw [pos.leftPointer,pointer_limb]
      have inputB : s.getReg .x29+16=limbAddress rightBase rightStart := by rw [pos.rightPointer,pointer_limb]
      have output : s.getReg .x30+16=limbAddress destBase start := by rw [pos.destPointer,pointer_limb]
      have aValue : s.getMem (s.getReg .x28+16)=BitVec.ofNat 64 a := by
        rw [inputA]
        simpa using pos.leftDigits 0 (by simp)
      have bValue : s.getMem (s.getReg .x29+16)=BitVec.ofNat 64 b := by
        rw [inputB]
        simpa using pos.rightDigits 0 (by simp)
      obtain ⟨next,digitRun,step⟩ := run_fusedDigit s factor a b carry borrow
        (by simpa using pos.pc) pos.factorReg factorFits aFits bFits pos.carryReg carryFits pos.borrowReg borrowFits
        pos.mask aValue bValue
        (by rw [inputA]; exact slotLimb_access layout.leftSafe _ index)
        (by rw [inputB]; exact slotLimb_access layout.rightSafe _ (by change rightStart<256; simp at rightRoom; omega))
        (by rw [output]; exact slotLimb_access layout.destSafe _ index)
      have held : FusedStable s next := by
        intro reg member
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact step.stable _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
      have newMemory (address : Word) (outside : address ≠ limbAddress destBase start) :
          next.getMem address=s.getMem address := by
        rw [step.memory,output,if_neg outside]
      have nextCapacity : start+left.length+1≤256 := by
        simpa only [List.length_cons,Nat.add_assoc] using capacity
      have rightCapacity : rightStart+right.length+1≤256 := by
        have len : left.length=right.length := by simpa using same
        omega
      have remaining : left.length≤255 := by omega
      have countTest : s.getReg .x31=1#64 ↔ left.length=0 := by
        rw [pos.counter]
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
      have nextPos : FusedPosition next leftBase rightBase destBase left right (start+1) (rightStart+1)
          factor (product/limbBase) digit.2 := by
        refine ⟨?_,?_,?_,?_,?_,(held .x21 (by simp)).trans pos.factorReg,step.carryOut,step.borrowOut,
          (held .x24 (by simp)).trans pos.mask,?_,?_⟩
        · rw [step.pc]
          by_cases empty : left.length=0
          · simp [empty,countTest.mpr empty]
          · have different : s.getReg .x31≠1#64 := fun eq => empty (countTest.mp eq)
            simp [empty,different]
        · rw [step.leftPointer,pos.leftPointer,pointer_next]
        · rw [step.rightPointer,pos.rightPointer,pointer_next]
        · rw [step.outputPointer,pos.destPointer,pointer_next]
        · rw [step.counter,pos.counter]
          exact wordSub (by simp) (by simp; omega)
        · exact read_next_window pos.leftDigits newMemory layout.leftSafe layout.destSafe layout.leftApart nextCapacity
        · intro i inside
          have separate : limbAddress rightBase (rightStart+1+i)≠limbAddress destBase start :=
            wordAddress_separate layout.rightSafe layout.destSafe layout.rightApart (16+8*(rightStart+1+i))
              (16+8*start) (by unfold Program.integerBytes; omega) (by unfold Program.integerBytes; omega)
          rw [newMemory _ separate]
          simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 i] using
            pos.rightDigits (i+1) (by simp; omega)
      obtain ⟨finish,tailRun,tail⟩ := ih next right (start+1) (rightStart+1) (product/limbBase) digit.2
        (by simpa using same) (by omega) (by omega) tailLeft tailRight nextProduct.2 nextBorrow nextPos
      refine ⟨finish,?_,tail.pc,?_,tail.counter,tail.carryReg,tail.borrowReg,?_,held.trans tail.stable,?_⟩
      · simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm] using digitRun.thenDo tailRun
      · simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 left.length] using tail.destPointer
      · change DigitsFrom finish destBase start (digit.1 ::
          (fusedScaleSub factor left right (product/limbBase) digit.2).digits)
        intro i inside
        cases i
        · have keep (j : Nat) (less : j < left.length) :
            limbAddress destBase start ≠ limbAddress destBase (start+1+j) :=
              slotLimb_distinct layout.destSafe _ _ index (by unfold Program.limbCapacity; omega) (by omega)
          have written : next.getMem (limbAddress destBase start)=BitVec.ofNat 64 digit.1 := by
            rw [step.memory,output,if_pos rfl]
          simpa using (tail.memory _ keep).trans written
        · rename_i j
          have bound : j<(fusedScaleSub factor left right (product/limbBase) digit.2).digits.length := by
            simpa using inside
          simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 j] using tail.written j bound
      · intro address outside
        have first : address ≠ limbAddress destBase start := by simpa using outside 0 (by simp)
        have late (i : Nat) (less : i < left.length) : address ≠ limbAddress destBase (start+1+i) := by
          simpa only [Nat.add_assoc,Nat.add_comm 1 i] using outside (i+1) (by simp; omega)
        exact (tail.memory address late).trans (newMemory address first)

end HermiteSVP.RiscvCandidate.RadixDivision
