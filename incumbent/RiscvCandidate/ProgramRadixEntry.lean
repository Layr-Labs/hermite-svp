import RiscvCandidate.ProgramRadixCommon

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordReadCount wordShift regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def entryInstructions : List Instr :=
  [.JAL .x0 4,.SRLI .x6 .x20 5,.BLTU .x6 .x5 (-1012)]

private def entryEnd (s : State) : State := entryInstructions.foldl execInstrBr s

structure RadixEntry (s t : State) (n d : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*(if n<d then 930 else 1184))
  length : t.getReg .x6=BitVec.ofNat 64 n
  stable : ∀ reg, reg≠.x6 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_radixEntry (s : State) (n d : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1181))
    (nreg : s.getReg .x20=BitVec.ofNat 64 (32*n))
    (dreg : s.getReg .x5=BitVec.ofNat 64 d)
    (nRoom : n≤256) (dRoom : d≤256) :
    ∃ t, Runs Program.image s t 3 3 ∧ RadixEntry s t n d := by
  have run : Runs Program.image s (entryEnd s) 3 3 := by
    apply ProgramNormalize.run_path entryInstructions [1181,1182,1183] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [entryInstructions,execInstrBr,pcSet,pc,signExtend21]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  have nWord : s.getReg .x20 >>> (5:Nat)=BitVec.ofNat 64 n := by rw [nreg,wordReadCount nRoom]
  have compare : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 d)=decide (n<d) := by
    rw [BitVec.ult,wordNat (by omega : n<2^64),wordNat (by omega : d<2^64)]
  refine ⟨_,run,?_,?_,?_,?_⟩
  · by_cases short : n<d <;>
      simp [entryEnd,entryInstructions,execInstrBr,pcSet,pc,signExtend13,signExtend21,
        MachineState.getReg_setPC,regSetReg,nWord,dreg,compare,short]
  · by_cases short : n<d <;>
      simp [entryEnd,entryInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,nWord,dreg,compare,short]
  · intro reg h6
    by_cases short : n<d <;>
      simp [entryEnd,entryInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,nWord,dreg,compare,short,h6]
  · intro addr
    by_cases short : n<d <;>
      simp [entryEnd,entryInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,nWord,dreg,
        compare,short,MachineState.getMem_setPC,MachineState.getMem_setReg]

private def copySetupInstructions : List Instr := [.ADDI .x14 .x17 0,.ADDI .x15 .x10 0,.ADDI .x22 .x6 0]
private def copySetupEnd (s : State) : State := copySetupInstructions.foldl execInstrBr s

structure CopySetup (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1221)
  source : t.getReg .x14=s.getReg .x17
  dest : t.getReg .x15=s.getReg .x10
  count : t.getReg .x22=s.getReg .x6
  stable : ∀ reg, reg≠.x14 → reg≠.x15 → reg≠.x22 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_copySetup (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1218)) :
    ∃ t, Runs Program.image s t 3 3 ∧ CopySetup s t := by
  have run : Runs Program.image s (copySetupEnd s) 3 3 := by
    apply ProgramNormalize.run_path copySetupInstructions [1218,1219,1220] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [copySetupInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [copySetupEnd,copySetupInstructions,execInstrBr,pcSet,pc,MachineState.getReg_setPC,regSetReg,signExtend12]
  intro reg a b c
  simp [a,b,c]

private def windowSetupInstructions : List Instr :=
  [.SD .x15 .x0 16,.SUB .x6 .x6 .x23,.SLLI .x7 .x6 3,.ADD .x27 .x10 .x7,.ADDI .x6 .x6 1]
private def windowSetupEnd (s : State) : State := windowSetupInstructions.foldl execInstrBr s

structure WindowSetup (s t : State) (n d : Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1232)
  count : t.getReg .x6=BitVec.ofNat 64 (n-d+1)
  pointer : t.getReg .x27=wordAddress (s.getReg .x10) (8*(n-d))
  stable : ∀ reg, reg≠.x6 → reg≠.x7 → reg≠.x27 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=if addr=limbAddress (s.getReg .x10) n then 0 else s.getMem addr

theorem run_windowSetup (s : State) (n d : Nat) (lower : d≤n) (room : n<256)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1227))
    (nreg : s.getReg .x6=BitVec.ofNat 64 n) (dreg : s.getReg .x23=BitVec.ofNat 64 d)
    (pointer : s.getReg .x15=wordAddress (s.getReg .x10) (8*n))
    (safe : SlotSafe (s.getReg .x10)) :
    ∃ t, Runs Program.image s t 5 5 ∧ WindowSetup s t n d := by
  have address : s.getReg .x15+16#64=limbAddress (s.getReg .x10) n := by rw [pointer]; exact pointer_limb _ _
  have writable : accessValid (s.getReg .x15+16#64) 8=true := by
    rw [address]; exact slotLimb_access safe _ room
  have run : Runs Program.image s (windowSetupEnd s) 5 5 := by
    apply ProgramNormalize.run_path windowSetupInstructions [1227,1228,1229,1230,1231] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [windowSetupInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> first | exact ordinary_store s .x15 .x0 16 (by simpa [signExtend12] using writable) | rfl
    · intro i; fin_cases i <;> rfl
  have diff : s.getReg .x6-s.getReg .x23=BitVec.ofNat 64 (n-d) := by
    rw [nreg,dreg]; exact wordSub lower (by omega)
  have stride : (s.getReg .x6-s.getReg .x23) <<< (3:Nat)=BitVec.ofNat 64 (8*(n-d)) := by
    rw [diff,wordShift]
    congr 1
    omega
  refine ⟨_,run,?_,?_,?_,?_,?_⟩
  · simp [windowSetupEnd,windowSetupInstructions,execInstrBr,pcSet,pc]
  · simp [windowSetupEnd,windowSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,diff,signExtend12]
    rw [BitVec.ofNat_add]
  · simp [windowSetupEnd,windowSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,stride,wordAddress]
  · intro reg a b c
    simp [windowSetupEnd,windowSetupInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regSetMem,a,b,c]
  · intro addr
    simp [windowSetupEnd,windowSetupInstructions,execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg,
      MachineState.getReg_setPC,memSetMem,regSetMem,regSetReg,regZero,signExtend12,address]

private def headerInstructions : List Instr :=
  [.SD .x16 .x6 8,.SD .x16 .x0 0,.SD .x10 .x23 8,.SD .x10 .x0 0]
private def headerEnd (s : State) : State := headerInstructions.foldl execInstrBr s

structure RadixHeaders (s t : State) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*1236)
  stable : ∀ reg, t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr =
    if addr=s.getReg .x10 then 0 else
    if addr=s.getReg .x10+8 then s.getReg .x23 else
    if addr=s.getReg .x16 then 0 else
    if addr=s.getReg .x16+8 then s.getReg .x6 else s.getMem addr

theorem run_radixHeaders (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1232))
    (qSafe : SlotSafe (s.getReg .x16)) (rSafe : SlotSafe (s.getReg .x10)) :
    ∃ t, Runs Program.image s t 4 4 ∧ RadixHeaders s t := by
  have q0 : accessValid (s.getReg .x16) 8=true := by
    simpa [wordAddress] using (wordAddress_access qSafe 0 (by decide) (by decide))
  have q8 : accessValid (s.getReg .x16+8#64) 8=true :=
    wordAddress_access qSafe 8 (by decide) (by decide)
  have r0 : accessValid (s.getReg .x10) 8=true := by
    simpa [wordAddress] using (wordAddress_access rSafe 0 (by decide) (by decide))
  have r8 : accessValid (s.getReg .x10+8#64) 8=true :=
    wordAddress_access rSafe 8 (by decide) (by decide)
  have run : Runs Program.image s (headerEnd s) 4 4 := by
    apply ProgramNormalize.run_path headerInstructions [1232,1233,1234,1235] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [headerInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> apply ordinary_store <;>
        simp [headerInstructions,execInstrBr,regSetReg,regSetMem,MachineState.getReg_setPC,signExtend12,
          q0,q8,r0,r8]
    · intro i; fin_cases i <;> rfl
  refine ⟨_,run,?_,?_,?_⟩
  · simp [headerEnd,headerInstructions,execInstrBr,pcSet,pc]
  · intro reg
    simp [headerEnd,headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem]
  · intro addr
    simp [headerEnd,headerInstructions,execInstrBr,MachineState.getReg_setPC,regSetMem,regZero,
      MachineState.getMem_setPC,MachineState.getMem_setReg,memSetMem,signExtend12]

end HermiteSVP.RiscvCandidate.RadixDivision
