import RiscvCandidate.ProgramRadixCommon

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub regSetReg regSetMem memSetMem regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def copyInstructions : List Instr :=
  [.LD .x7 .x14 16,.SD .x15 .x7 16,.ADDI .x14 .x14 8,.ADDI .x15 .x15 8,
    .ADDI .x22 .x22 (-1),.BNE .x22 .x0 (-20)]

private def copyEnd (s : State) : State := copyInstructions.foldl execInstrBr s

private def CopyStable (s t : State) : Prop :=
  ∀ reg, reg≠.x7 → reg≠.x14 → reg≠.x15 → reg≠.x22 → t.getReg reg=s.getReg reg

private structure CopyStep (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if s.getReg .x22=1#64 then 1227 else 1221))
  source : t.getReg .x14=s.getReg .x14+8#64
  dest : t.getReg .x15=s.getReg .x15+8#64
  count : t.getReg .x22=s.getReg .x22-1#64
  stable : CopyStable s t
  memory : ∀ addr, t.getMem addr=if addr=s.getReg .x15+16 then
    s.getMem (s.getReg .x14+16) else s.getMem addr

private theorem run_copyStep (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1221))
    (readable : accessValid (s.getReg .x14+16) 8=true)
    (writable : accessValid (s.getReg .x15+16) 8=true) :
    ∃ t, Runs Program.image s t 6 6 ∧ CopyStep s t := by
  have run : Runs Program.image s (copyEnd s) 6 6 := by
    apply ProgramNormalize.run_path copyInstructions [1221,1222,1223,1224,1225,1226] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [copyInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> try rfl
      · exact ordinary_load s .x7 .x14 16 (by simpa [signExtend12] using readable)
      · apply ordinary_store
        simpa [copyInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12] using writable
    · intro i; fin_cases i <;> rfl
  have immediate : signExtend12 4095#12=18446744073709551615#64 := by decide
  have counter : s.getReg .x22+18446744073709551615#64=0#64 ↔ s.getReg .x22=1#64 := by
    rw [← (show 1#64+18446744073709551615#64=0#64 by decide),BitVec.add_left_inj]
  refine ⟨_,run,?_,?_,?_,?_,?_,?_⟩
  · by_cases zero : s.getReg .x22=1#64 <;>
      simp [copyEnd,copyInstructions,execInstrBr,pcSet,pc,MachineState.getReg_setPC,regSetMem,
        regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend13]
  · by_cases zero : s.getReg .x22=1#64 <;>
      simp [copyEnd,copyInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,
        regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend12]
  · by_cases zero : s.getReg .x22=1#64 <;>
      simp [copyEnd,copyInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,
        regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend12]
  · by_cases zero : s.getReg .x22=1#64 <;>
      simp [copyEnd,copyInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,
        regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend12,BitVec.sub_eq_add_neg]
  · intro reg h7 h14 h15 h22
    by_cases zero : s.getReg .x22=1#64 <;>
      simp [copyEnd,copyInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,
        regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend12,h7,h14,h15,h22]
  · intro addr
    change (copyEnd s).getMem addr=if addr=s.getReg .x15+16#64 then s.getMem (s.getReg .x14+16#64) else _
    by_cases zero : s.getReg .x22=1#64 <;>
      simp [copyEnd,copyInstructions,execInstrBr,MachineState.getReg_setPC,MachineState.getMem_setPC,
        MachineState.getMem_setReg,memSetMem,regSetMem,regSetReg,regZero,bne_iff_ne,immediate,counter,zero,signExtend12]

private def CopiedPrefix (s : State) (base : Word) (numerator : List Nat) (count : Nat) : Prop :=
  ∀ j<count, s.getMem (limbAddress base j)=BitVec.ofNat 64 (numerator[j]?.getD 0)

structure CopyPosition (s : State) (negative : Bool) (numerator : List Nat) (count remaining : Nat) : Prop where
  length : count+remaining=numerator.length
  pc : s.pc=BitVec.ofNat 64 (4096+4*(if remaining=0 then 1227 else 1221))
  source : s.getReg .x14=wordAddress (s.getReg .x17) (8*count)
  dest : s.getReg .x15=wordAddress (s.getReg .x10) (8*count)
  remainingReg : s.getReg .x22=BitVec.ofNat 64 remaining
  stored : Stores s (s.getReg .x17) negative numerator
  copied : CopiedPrefix s (s.getReg .x10) numerator count
  sourceSafe : SlotSafe (s.getReg .x17)
  destSafe : SlotSafe (s.getReg .x10)
  apart : SlotsDisjoint (s.getReg .x17) (s.getReg .x10)

structure CopyResult (s t : State) (negative : Bool) (numerator : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1227)
  dest : t.getReg .x15=wordAddress (s.getReg .x10) (8*numerator.length)
  copied : DigitsFrom t (s.getReg .x10) 0 numerator
  stable : CopyStable s t
  memory : ∀ addr, (∀ j<numerator.length, addr≠limbAddress (s.getReg .x10) j) → t.getMem addr=s.getMem addr

theorem run_copyNumerator {s : State} {negative : Bool} {numerator : List Nat} {count remaining : Nat}
    (pos : CopyPosition s negative numerator count remaining) :
    ∃ t, Runs Program.image s t (6*remaining) (6*remaining) ∧ CopyResult s t negative numerator := by
  induction remaining generalizing s count with
  | zero =>
    have len : count=numerator.length := by simpa using pos.length
    refine ⟨s,Runs.zero _ _,by simpa using pos.pc,by simpa [len] using pos.dest,?_,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩
    intro j inside
    rw [Nat.zero_add]
    exact pos.copied j (inside.trans_eq len.symm)
  | succ left ih =>
    have length : count+left+1=numerator.length := by simpa [Nat.add_assoc] using pos.length
    have numRoom : numerator.length≤256 := pos.stored.2.2.1
    have index : count<numerator.length := by omega
    have space : count<256 := by omega
    have sourceAddress : s.getReg .x14+16=limbAddress (s.getReg .x17) count := by rw [pos.source,pointer_limb]
    have dest : s.getReg .x15+16=limbAddress (s.getReg .x10) count := by rw [pos.dest,pointer_limb]
    obtain ⟨t,run,step⟩ := run_copyStep s (by simpa using pos.pc)
      (by rw [sourceAddress]; exact slotLimb_access pos.sourceSafe _ space)
      (by rw [dest]; exact slotLimb_access pos.destSafe _ space)
    have sourceBase := step.stable .x17 (by decide) (by decide) (by decide) (by decide)
    have destBase := step.stable .x10 (by decide) (by decide) (by decide) (by decide)
    have frame (addr : Word) (miss : addr≠limbAddress (s.getReg .x10) count) : t.getMem addr=s.getMem addr := by
      rw [step.memory,dest,if_neg miss]
    have sourceKeep : Stores t (t.getReg .x17) negative numerator := by
      rw [sourceBase]
      apply stores_of_slot_memory s t _ _ _ pos.stored
      intro i inside
      exact frame _ (wordAddress_separate pos.sourceSafe pos.destSafe pos.apart i (16+8*count) inside (by unfold Program.integerBytes; omega))
    have copied : CopiedPrefix t (t.getReg .x10) numerator (count+1) := by
      intro j inside
      rw [destBase]
      by_cases same : j=count
      · subst j
        rw [step.memory,dest,if_pos rfl,sourceAddress]
        have read := pos.stored.2.2.2.2.2.2 ⟨count,index⟩
        simpa only [List.getElem?_eq_getElem index,Option.getD_some] using read
      · have diff : limbAddress (s.getReg .x10) j≠limbAddress (s.getReg .x10) count :=
          slotLimb_distinct pos.destSafe _ _ (by unfold Program.limbCapacity; omega) space same
        rw [frame _ diff]
        exact pos.copied j (by omega)
    have remains (h : s.getReg .x22=1#64) : left=0 := by
      have value := congrArg BitVec.toNat h
      rw [pos.remainingReg,wordNat (by omega : left+1<2^64)] at value
      change left+1=1 at value
      omega
    have next : CopyPosition t negative numerator (count+1) left := by
      refine ⟨by omega,?_,?_,?_,?_,sourceKeep,copied,by rw [sourceBase]; exact pos.sourceSafe,by rw [destBase]; exact pos.destSafe,
        by rw [sourceBase,destBase]; exact pos.apart⟩
      · rw [step.pc]
        by_cases zero : left=0
        · have creg : s.getReg .x22=1#64 := by rw [pos.remainingReg,zero]
          simp [zero,creg]
        · have notOne : s.getReg .x22≠1#64 := fun h => zero (remains h)
          simp [zero,notOne]
      · rw [step.source,sourceBase,pos.source,pointer_next]
      · rw [step.dest,destBase,pos.dest,pointer_next]
      · rw [step.count,pos.remainingReg]
        exact wordSub (by omega) (by omega)
    obtain ⟨finish,tailRun,result⟩ := ih next
    refine ⟨finish,?_,result.pc,?_,?_,?_,?_⟩
    · simpa [Nat.mul_succ,Nat.add_comm] using run.thenDo tailRun
    · simpa only [destBase] using result.dest
    · simpa only [destBase] using result.copied
    · intro reg a b c d
      exact (result.stable reg a b c d).trans (step.stable reg a b c d)
    · intro addr outside
      rw [result.memory addr (by rwa [destBase]),frame addr (outside count index)]

end HermiteSVP.RiscvCandidate.RadixDivision
