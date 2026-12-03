import RiscvCandidate.ProgramRadixCommon
import RiscvCandidate.ProgramRadixWindowMath
import RiscvCandidate.ProgramEstimateMath
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift regSetReg regSetMem regZero pcSet ordinary_load)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem shiftRightNat (value amount : Nat) (fits : value<2^64) (small : amount<64) :
    BitVec.ofNat 64 value >>> ((BitVec.ofNat 64 amount).toNat%64)=BitVec.ofNat 64 (value/2^amount) := by
  rw [wordNat (small.trans (by decide : (64:Nat)<2^64)),Nat.mod_eq_of_lt small]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,wordNat fits,Nat.shiftRight_eq_div_pow,wordNat ((Nat.div_le_self _ _).trans_lt fits)]

def leadingWindowAddress (s : State) : Word :=
  s.getReg .x27 + ((s.getReg .x23 <<< (3:Nat))+18446744073709551600#64)

private def leadingInstructions : List Instr :=
  [.ADDI .x7 .x23 (-2),.SLLI .x7 .x7 3,.ADD .x8 .x27 .x7,.LD .x22 .x8 32,
    .SRL .x15 .x22 .x13,.BNE .x15 .x0 40]
private def leadingEnd (s : State) : State := leadingInstructions.foldl execInstrBr s

structure LeadingWindow (s t : State) (upper shift : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if upper<2^(32-shift) then 1242 else 1251))
  address : t.getReg .x8=leadingWindowAddress s
  upper : t.getReg .x22=BitVec.ofNat 64 upper
  stable : ∀ reg, reg≠.x7 → reg≠.x8 → reg≠.x22 → reg≠.x15 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_leadingWindow (s : State) (upper shift : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1236))
    (upperWord : s.getMem (leadingWindowAddress s+32#64)=BitVec.ofNat 64 upper)
    (upperFit : upper<2^32) (shiftFit : shift≤31)
    (opposite : s.getReg .x13=BitVec.ofNat 64 (32-shift))
    (safe : accessValid (leadingWindowAddress s+32#64) 8=true) :
    ∃ t, Runs Program.image s t 6 6 ∧ LeadingWindow s t upper shift := by
  have run : Runs Program.image s (leadingEnd s) 6 6 := by
    apply ProgramNormalize.run_path leadingInstructions [1236,1237,1238,1239,1240,1241] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [leadingInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i
      · rfl
      · rfl
      · rfl
      · apply ordinary_load
        simpa [leadingInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12,
          leadingWindowAddress] using safe
      · rfl
      · rfl
    · intro i; fin_cases i <;> rfl
  have shifted : BitVec.ofNat 64 upper >>> ((s.getReg .x13).toNat%64) =
      BitVec.ofNat 64 (upper/2^(32-shift)) := by
    rw [opposite,shiftRightNat upper (32-shift) (upperFit.trans (by decide)) (by omega)]
  have flag : (BitVec.ofNat 64 (upper/2^(32-shift))=0#64) ↔ upper<2^(32-shift) := by
    constructor
    · intro h
      have value := congrArg BitVec.toNat h
      rw [wordNat ((Nat.div_le_self _ _).trans_lt (upperFit.trans (by decide : (2:Nat)^32<2^64)))] at value
      rcases Nat.div_eq_zero_iff.mp value with impossible | h
      · exact ((Nat.two_pow_pos _).ne' impossible).elim
      · exact h
    · intro h
      rw [Nat.div_eq_of_lt h]
  have actual : s.getMem (s.getReg .x27+((s.getReg .x23 <<< (3:Nat))+18446744073709551600#64)+32#64) =
      BitVec.ofNat 64 upper := upperWord
  refine ⟨_,run,?_,?_,?_,?_,?_⟩
  · by_cases fit : upper<2^(32-shift) <;>
      simp [leadingEnd,leadingInstructions,execInstrBr,regSetReg,regZero,pcSet,pc,
        MachineState.getReg_setPC,signExtend13,signExtend12,bne_iff_ne,leadingWindowAddress,
        actual,shifted,flag,fit]
  · by_cases fit : upper<2^(32-shift) <;>
      simp [leadingEnd,leadingInstructions,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,
        signExtend12,bne_iff_ne,leadingWindowAddress,actual,shifted,flag,fit]
  · by_cases fit : upper<2^(32-shift) <;>
      simp [leadingEnd,leadingInstructions,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,
        signExtend12,bne_iff_ne,leadingWindowAddress,actual,shifted,flag,fit]
  · intro reg a b c d
    by_cases fit : upper<2^(32-shift) <;>
      simp [leadingEnd,leadingInstructions,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,
        signExtend12,bne_iff_ne,leadingWindowAddress,actual,shifted,flag,fit,a,b,c,d]
  · intro addr
    by_cases fit : upper<2^(32-shift) <;>
      simp [leadingEnd,leadingInstructions,execInstrBr,regSetReg,regZero,MachineState.getReg_setPC,
        MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12,bne_iff_ne,
        leadingWindowAddress,actual,shifted,flag,fit]

private def packWindowInstructions : List Instr :=
  [.LD .x14 .x8 24,.LD .x15 .x8 16,.SLLI .x7 .x22 32,.ADD .x7 .x7 .x14,
    .SLL .x7 .x7 .x11,.SRL .x15 .x15 .x13,.ADD .x15 .x7 .x15]
private def packWindowEnd (s : State) : State := packWindowInstructions.foldl execInstrBr s

structure PackedWindow (s t : State) (value : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1249)
  word : t.getReg .x15=BitVec.ofNat 64 value
  stable : ∀ reg, reg≠.x7 → reg≠.x14 → reg≠.x15 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_packWindow (s : State) (upper mid low shift : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1242))
    (upperWord : s.getReg .x22=BitVec.ofNat 64 upper)
    (midWord : s.getMem (s.getReg .x8+24#64)=BitVec.ofNat 64 mid)
    (lowWord : s.getMem (s.getReg .x8+16#64)=BitVec.ofNat 64 low)
    (shiftWord : s.getReg .x11=BitVec.ofNat 64 shift)
    (opposite : s.getReg .x13=BitVec.ofNat 64 (32-shift))
    (lowFit : low<2^32) (shiftFit : shift≤31)
    (midSafe : accessValid (s.getReg .x8+24#64) 8=true)
    (lowSafe : accessValid (s.getReg .x8+16#64) 8=true) :
    ∃ t, Runs Program.image s t 7 7 ∧
      PackedWindow s t ((2^32*upper+mid)*2^shift+low/2^(32-shift)) := by
  have run : Runs Program.image s (packWindowEnd s) 7 7 := by
    apply ProgramNormalize.run_path packWindowInstructions [1242,1243,1244,1245,1246,1247,1248] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [packWindowInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> try rfl
      · exact ordinary_load s .x14 .x8 24 (by simpa [signExtend12] using midSafe)
      · apply ordinary_load
        simpa [packWindowInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using lowSafe
    · intro i; fin_cases i <;> rfl
  have shiftNat : (BitVec.ofNat 64 shift).toNat=shift := wordNat (by omega)
  refine ⟨_,run,?_,?_,?_,?_⟩
  · simp [packWindowEnd,packWindowInstructions,execInstrBr,pcSet,pc]
  · have memoryValue : (packWindowEnd s).getReg .x15=
        ((s.getReg .x22 <<< (32:Nat))+s.getMem (s.getReg .x8+24#64)) <<< ((s.getReg .x11).toNat%64) +
          (s.getMem (s.getReg .x8+16#64) >>> ((s.getReg .x13).toNat%64)) := by
      simp [packWindowEnd,packWindowInstructions,execInstrBr,MachineState.getReg_setPC,MachineState.getMem_setPC,
        MachineState.getMem_setReg,regSetReg,signExtend12]
    rw [memoryValue,upperWord,midWord,shiftWord,shiftNat,Nat.mod_eq_of_lt (by omega : shift<64),
      wordShift,← BitVec.ofNat_add,wordShift,lowWord,opposite,
      shiftRightNat _ _ (lowFit.trans (by decide)) (by omega),← BitVec.ofNat_add]
    congr 1
    ring
  · intro reg a b c
    simp [packWindowEnd,packWindowInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,a,b,c]
  · intro addr; rfl

private def clampInstruction : Instr := .ADDI .x21 .x24 0

theorem run_saturate (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1251)) :
    ∃ t, Runs Program.image s t 1 1 ∧ t.pc=BitVec.ofNat 64 (4096+4*1252) ∧
      t.getReg .x21=s.getReg .x24 ∧
      (∀ reg, reg≠.x21 → t.getReg reg=s.getReg reg) ∧ (∀ addr, t.getMem addr=s.getMem addr) := by
  let t := execInstrBr s clampInstruction
  have run : Runs Program.image s t 1 1 := by
    apply ProgramNormalize.run_path [clampInstruction] [1251] s rfl
    · intro i; fin_cases i; rfl
    · intro i; fin_cases i; exact pc
    · intro i; fin_cases i; decide
    · intro i; fin_cases i; rfl
    · intro i; fin_cases i; rfl
  refine ⟨t,run,?_,?_,?_,?_⟩
  · simp [t,clampInstruction,execInstrBr,pcSet,pc]
  · simp [t,clampInstruction,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12]
  · intro reg different
    simp [t,clampInstruction,execInstrBr,regSetReg,MachineState.getReg_setPC,different]
  · intro addr; rfl

structure ClampedEstimate (s t : State) (guess : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1252)
  factor : t.getReg .x21=BitVec.ofNat 64 guess
  stable : ∀ reg, reg≠.x21 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_clampedEstimate (s : State) (n d : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1249))
    (numerator : s.getReg .x15=BitVec.ofNat 64 n)
    (divisor : s.getReg .x12=BitVec.ofNat 64 d)
    (nFits : n<2^64) (dFits : d<2^64) (positive : 0<d)
    (mask : s.getReg .x24=4294967295#64) :
    ∃ t steps cycles, Runs Program.image s t steps cycles ∧ cycles≤6 ∧
      ClampedEstimate s t (min (limbBase-1) (n/d)) := by
  let i := Instr.DIVU .x21 .x15 .x12
  let divided := execInstrBr s i
  have divideRun : Runs Program.image s divided 1 4 :=
    Runs.ordinary (fetch_fast Program.image s 1249 _ (by decide) pc (by rfl)) (by rfl)
  have nextPc : divided.pc=BitVec.ofNat 64 (4096+4*1250) := by simp [divided,i,execInstrBr,pcSet,pc]
  have stable (reg : Reg) (diff : reg≠.x21) : divided.getReg reg=s.getReg reg := by
    simp [divided,i,execInstrBr,regSetReg,MachineState.getReg_setPC,diff]
  have mem (addr : Word) : divided.getMem addr=s.getMem addr := rfl
  have ordinary := (packedWord_divrem (s.getReg .x15) (s.getReg .x12) (by rwa [divisor,wordNat dFits])).1
  have result : divided.getReg .x21=BitVec.ofNat 64 (n/d) := by
    simp only [divided,i,execInstrBr,MachineState.getReg_setPC,regSetReg,if_neg (show Reg.x21≠Reg.x0 by decide),if_true]
    apply BitVec.eq_of_toNat_eq
    rw [ordinary,numerator,divisor,wordNat nFits,wordNat dFits,
      wordNat ((Nat.div_le_self n d).trans_lt nFits)]
  have limit : divided.getReg .x24=4294967295#64 := (stable _ (by decide)).trans mask
  have fits : n/d<2^64 := (Nat.div_le_self n d).trans_lt nFits
  have test : (divided.getReg .x24).ult (divided.getReg .x21) = decide (limbBase-1<n/d) := by
    rw [result,limit,BitVec.ult,wordNat fits]
    rfl
  let b := Instr.BGEU .x24 .x21 8
  let checked := execInstrBr divided b
  have branch : Runs Program.image divided checked 1 1 := by
    apply ProgramNormalize.run_path [b] [1250] divided rfl
    · intro j; fin_cases j; rfl
    · intro j; fin_cases j; exact nextPc
    · intro j; fin_cases j; decide
    · intro j; fin_cases j; rfl
    · intro j; fin_cases j; rfl
  have checkedPC : checked.pc=BitVec.ofNat 64 (4096+4*(if limbBase-1<n/d then 1251 else 1252)) := by
    by_cases large : limbBase-1<n/d <;> simp [checked,b,execInstrBr,signExtend13,pcSet,nextPc,test,large]
  have regs (reg : Reg) : checked.getReg reg=divided.getReg reg := by
    by_cases large : limbBase-1<n/d <;> simp [checked,b,execInstrBr,MachineState.getReg_setPC,test,large]
  have memory (addr : Word) : checked.getMem addr=divided.getMem addr := by
    by_cases large : limbBase-1<n/d <;> simp [checked,b,execInstrBr,MachineState.getMem_setPC,test,large]
  by_cases large : limbBase-1<n/d
  · obtain ⟨t,saturate,atDigit,clamped,kept,stored⟩ := run_saturate checked (by simpa [large] using checkedPC)
    refine ⟨t,_,_,(divideRun.thenDo branch).thenDo saturate,by decide,atDigit,?_,?_,?_⟩
    · rw [clamped,regs,limit,min_eq_left large.le]
      rfl
    · intro reg outside; exact (kept reg outside).trans ((regs reg).trans (stable reg outside))
    · intro addr; exact (stored addr).trans ((memory addr).trans (mem addr))
  · refine ⟨checked,_,_,divideRun.thenDo branch,by decide,by simpa [large] using checkedPC,?_,?_,?_⟩
    · rw [regs,result,min_eq_right (Nat.not_lt.mp large)]
    · intro reg outside; exact (regs reg).trans (stable reg outside)
    · intro addr; exact (memory addr).trans (mem addr)

theorem run_testEstimate (s : State) (guess : Nat) (fits : guess<limbBase)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1252)) (q : s.getReg .x21=BitVec.ofNat 64 guess) :
    ∃ t, Runs Program.image s t 1 1 ∧
      t.pc=BitVec.ofNat 64 (4096+4*(if guess=0 then 1303 else 1253)) ∧
      (∀ reg, t.getReg reg=s.getReg reg) ∧ (∀ addr, t.getMem addr=s.getMem addr) := by
  let i := Instr.BEQ .x21 .x0 204
  let t := execInstrBr s i
  have run : Runs Program.image s t 1 1 := by
    apply ProgramNormalize.run_path [i] [1252] s rfl
    · intro j; fin_cases j; rfl
    · intro j; fin_cases j; exact pc
    · intro j; fin_cases j; decide
    · intro j; fin_cases j; rfl
    · intro j; fin_cases j; rfl
  have zero : (BitVec.ofNat 64 guess=0#64) ↔ guess=0 := by
    constructor
    · intro h
      have value := congrArg BitVec.toNat h
      rw [wordNat (fits.trans (by decide : limbBase<2^64))] at value
      exact value
    · intro h; rw [h]
  refine ⟨t,run,?_,?_,?_⟩
  · by_cases h : guess=0 <;> simp [t,i,execInstrBr,pcSet,pc,q,regZero,beq_iff_eq,zero,h,signExtend13]
  · intro reg
    by_cases h : guess=0 <;> simp [t,i,execInstrBr,q,regZero,beq_iff_eq,zero,h,MachineState.getReg_setPC]
  · intro addr
    by_cases h : guess=0 <;> simp [t,i,execInstrBr,q,regZero,beq_iff_eq,zero,h,MachineState.getMem_setPC]

end HermiteSVP.RiscvCandidate.RadixDivision
