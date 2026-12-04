import RiscvCandidate.ProgramRadixTail
import RiscvCandidate.ProgramRadixWindowMath

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat regSetReg regSetMem memSetMem regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def highInstructions : List Instr :=
  [.LD .x7 .x30 16,.ADD .x7 .x7 .x25,.SRLI .x8 .x7 32,.AND .x7 .x7 .x24,
    .SD .x30 .x7 16,.BEQ .x8 .x0 (-84)]

private def highEnd (s : State) : State := highInstructions.foldl execInstrBr s

structure HighResult (s t : State) (high carry : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if (high+carry)/limbBase=0 then 1281 else 1303))
  stable : ∀ reg, reg≠.x7 → reg≠.x8 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=if address=s.getReg .x30+16 then
    BitVec.ofNat 64 ((high+carry)%limbBase) else s.getMem address

theorem run_highCorrection (s : State) (high carry : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1297))
    (hi : s.getMem (s.getReg .x30+16)=BitVec.ofNat 64 high)
    (c : s.getReg .x25=BitVec.ofNat 64 carry)
    (mask : s.getReg .x24=4294967295#64)
    (highFit : high<limbBase) (carryFit : carry<2)
    (safe : accessValid (s.getReg .x30+16) 8=true) :
    ∃ t, Runs Program.image s t 6 6 ∧ HighResult s t high carry := by
  have run : Runs Program.image s (highEnd s) 6 6 := by
    apply ProgramNormalize.run_path highInstructions [1297,1298,1299,1300,1301,1302] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [highInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> try rfl
      · exact ordinary_load s .x7 .x30 16 (by simpa [signExtend12] using safe)
      · apply ordinary_store
        simpa [highInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using safe
    · intro i; fin_cases i <;> rfl
  let total := high+carry
  have fits : total<2^64 := by
    have base : limbBase=2^32 := rfl
    omega
  change s.getMem (s.getReg .x30+16#64)=_ at hi
  have sumWord : s.getMem (s.getReg .x30+16#64)+s.getReg .x25=BitVec.ofNat 64 total := by
    rw [hi,c,← BitVec.ofNat_add]
  have word := split_sum_word total fits
  have clipped : BitVec.ofNat 64 total &&& s.getReg .x24=BitVec.ofNat 64 (total%limbBase) := by
    rw [mask]
    exact word.1
  have flag : (BitVec.ofNat 64 (total/limbBase)=0#64) ↔ total/limbBase=0 := by
    constructor
    · intro h
      have h' := congrArg BitVec.toNat h
      rw [wordNat ((Nat.div_le_self total limbBase).trans_lt fits)] at h'
      exact h'
    · intro h; rw [h]
  refine ⟨_,run,?_,?_,?_⟩
  · change (highEnd s).pc=BitVec.ofNat 64 (4096+4*(if total/limbBase=0 then 1281 else 1303))
    by_cases zero : total/limbBase=0 <;>
      simp [highEnd,highInstructions,execInstrBr,pcSet,pc,MachineState.getReg_setPC,regSetReg,
        regSetMem,regZero,MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12,
        signExtend13,beq_iff_eq,sumWord,word.2,flag,zero]
  · intro reg h7 h8
    by_cases zero : total/limbBase=0 <;>
      simp [highEnd,highInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,h7,h8,
        pcSet,regZero,MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12,
        beq_iff_eq,sumWord,word.2,flag,zero]
  · intro address
    change (highEnd s).getMem address=if address=s.getReg .x30+16#64 then _ else _
    by_cases zero : total/limbBase=0 <;>
      simp [highEnd,highInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,
        MachineState.getMem_setPC,MachineState.getMem_setReg,memSetMem,signExtend12,regZero,
        beq_iff_eq,sumWord,word.2,flag,zero,clipped] <;> rfl

end HermiteSVP.RiscvCandidate.RadixDivision
