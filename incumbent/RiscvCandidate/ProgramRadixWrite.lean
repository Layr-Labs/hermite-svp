import RiscvCandidate.ProgramRadixCommon

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub regSetReg regSetMem memSetMem regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def writeInstructions : List Instr :=
  [.SUB .x28 .x27 .x10,.ADD .x28 .x16 .x28,.SD .x28 .x21 16,
    .ADDI .x27 .x27 (-8),.ADDI .x6 .x6 (-1),.BNE .x6 .x0 (-288)]

private def writeEnd (s : State) : State := writeInstructions.foldl execInstrBr s

structure WriteDigit (s t : State) (offset digit : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if offset=0 then 1309 else 1236))
  remaining : t.getReg .x6=BitVec.ofNat 64 offset
  next : 0<offset → t.getReg .x27=wordAddress (s.getReg .x10) (8*(offset-1))
  stable : ∀ reg, reg≠.x6 → reg≠.x27 → reg≠.x28 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=if addr=limbAddress (s.getReg .x16) offset then
    BitVec.ofNat 64 digit else s.getMem addr

theorem run_writeRadixDigit (s : State) (offset digit : Nat) (room : offset<256)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1303))
    (count : s.getReg .x6=BitVec.ofNat 64 (offset+1))
    (window : s.getReg .x27=wordAddress (s.getReg .x10) (8*offset))
    (estimate : s.getReg .x21=BitVec.ofNat 64 digit) (safe : SlotSafe (s.getReg .x16)) :
    ∃ t, Runs Program.image s t 6 6 ∧ WriteDigit s t offset digit := by
  have qPointer : s.getReg .x16+(s.getReg .x27-s.getReg .x10) =
      wordAddress (s.getReg .x16) (8*offset) := by
    rw [window]
    unfold wordAddress
    rw [BitVec.add_comm (s.getReg .x10),BitVec.add_sub_cancel]
  have address : s.getReg .x16+(s.getReg .x27-s.getReg .x10)+16=limbAddress (s.getReg .x16) offset := by
    rw [qPointer,pointer_limb]
  have writable : accessValid (s.getReg .x16+(s.getReg .x27-s.getReg .x10)+16) 8=true := by
    rw [address]; exact slotLimb_access safe _ room
  have run : Runs Program.image s (writeEnd s) 6 6 := by
    apply ProgramNormalize.run_path writeInstructions [1303,1304,1305,1306,1307,1308] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [writeInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> try rfl
      apply ordinary_store
      simpa [writeInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using writable
    · intro i; fin_cases i <;> rfl
  have dec : s.getReg .x6+signExtend12 4095#12=BitVec.ofNat 64 offset := by
    rw [count,show signExtend12 4095#12 = -1#64 by decide,← BitVec.sub_eq_add_neg]
    simpa using wordSub (a:=offset+1) (b:=1) (by omega) (by omega)
  have decValue : s.getReg .x6+18446744073709551615#64=BitVec.ofNat 64 offset := dec
  have notZero : (BitVec.ofNat 64 offset=0#64) ↔ offset=0 := by
    constructor
    · intro equal
      have test := congrArg BitVec.toNat equal
      rw [wordNat (by omega : offset<2^64)] at test
      exact test
    · intro equal; rw [equal]
  refine ⟨_,run,?_,?_,?_,?_,?_⟩
  · by_cases zero : offset=0 <;>
      simp [writeEnd,writeInstructions,execInstrBr,pcSet,pc,regSetReg,regSetMem,regZero,bne_iff_ne,
        MachineState.getReg_setPC,dec,notZero,zero,signExtend13]
  · by_cases zero : offset=0 <;>
      simp [writeEnd,writeInstructions,execInstrBr,pcSet,regSetReg,regSetMem,regZero,bne_iff_ne,
        MachineState.getReg_setPC,dec,notZero,zero]
  · intro positive
    have previous : s.getReg .x27+signExtend12 4088#12=wordAddress (s.getReg .x10) (8*(offset-1)) := by
      have countEq : 8*offset-8=8*(offset-1) := by omega
      rw [window,wordAddress,wordAddress,BitVec.add_assoc,
        show signExtend12 4088#12 = -BitVec.ofNat 64 8 by decide,← BitVec.sub_eq_add_neg,
        wordSub (by omega : 8≤8*offset) (by omega : 8*offset<2^64),countEq]
    simp [writeEnd,writeInstructions,execInstrBr,pcSet,regSetReg,regSetMem,regZero,bne_iff_ne,
      MachineState.getReg_setPC,dec,notZero,positive.ne',previous]
  · intro reg h6 h27 h28
    by_cases zero : offset=0 <;>
      simp [writeEnd,writeInstructions,execInstrBr,pcSet,regSetReg,regSetMem,regZero,bne_iff_ne,
        MachineState.getReg_setPC,dec,notZero,zero,h6,h27,h28]
  · intro addr
    have actual : s.getReg .x16+(s.getReg .x27-s.getReg .x10)+16#64=limbAddress (s.getReg .x16) offset :=
      address
    by_cases zero : offset=0 <;>
      simp [writeEnd,writeInstructions,execInstrBr,pcSet,regSetReg,regSetMem,regZero,bne_iff_ne,
        MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
        memSetMem,signExtend12,decValue,notZero,zero,actual,estimate]

end HermiteSVP.RiscvCandidate.RadixDivision
