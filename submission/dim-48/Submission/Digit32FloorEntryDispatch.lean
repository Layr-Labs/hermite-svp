import Submission.Digit32FloorEntryInput

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 LimbMemory Digit32MemorySplice

private theorem bltu_pc (s : State) (rs rt : Reg) (off : BitVec 13) :
    (execInstrBr s (.BLTU rs rt off)).pc=
      if (s.getReg rs).toNat<(s.getReg rt).toNat then s.pc+signExtend13 off else s.pc+4 := by
  simp only [execInstrBr,BitVec.ult_eq_decide,decide_eq_true_eq]
  split <;> rfl

theorem lengthLess_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 10) :
    (lengthLess s).pc=if (s.getReg .x22).toNat<(s.getReg .x23).toNat then pcAt start 28 else pcAt start 11 := by
  rw [lengthLess,bltu_pc,pc]
  split
  · exact pcAt_add start 10 18
  · exact pcAt_add start 10 1

theorem lengthGreater_pc (s : State) (start : Nat) (pc : s.pc=pcAt start 11) :
    (lengthGreater s).pc=if (s.getReg .x23).toNat<(s.getReg .x22).toNat then pcAt start 37 else pcAt start 12 := by
  rw [lengthGreater,bltu_pc,pc]
  split
  · exact pcAt_add start 11 26
  · exact pcAt_add start 11 1

theorem lengthLess_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 10) : Cps whole regions s (lengthLess s) 1 :=
  instruction_cps whole start bounded placed 10 (by decide) (.BLTU .x22 .x23 72) rfl rfl
    regions s pc (by cases regions <;> rfl) (by rfl)

theorem lengthGreater_cps (whole : Image) (start : Nat) (bounded : start+251<2^40)
    (placed : Placed whole start) (regions : Option MemoryRegions) (s : State)
    (pc : s.pc=pcAt start 11) : Cps whole regions s (lengthGreater s) 1 :=
  instruction_cps whole start bounded placed 11 (by decide) (.BLTU .x23 .x22 104) rfl rfl
    regions s pc (by cases regions <;> rfl) (by rfl)

variable {whole : Image} {regions : Option MemoryRegions} {start heap n m : Nat} {s t : State} {negative : Bool}

theorem compare_input (input : Input whole regions start s heap n n negative)
    (basic : Basic s t n n negative) (pc : t.pc=pcAt start 12) :
    Compare.Input whole regions start (compareSetupState t) (n-1) := by
  have nextBasic := basic.transfer (compareSetup_memory t)
    (fun r apart => compareSetup_register t r (by simp_all))
  have size : n-1+1=n := by have positive := input.nPositive;omega
  refine ⟨compareSetup_pc t start pc,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [nextBasic.keep .x18 (by simp [Kept]),size];exact input.nSpace
  · rw [nextBasic.keep .x19 (by simp [Kept]),size];exact input.mSpace
  · rw [(compareSetup_values t).1,basic.numerator,last_address _ n input.nPositive,
      compareSetup_register t .x18 (by simp)]
    rfl
  · rw [(compareSetup_values t).2.1,basic.numerator,last_address _ n input.nPositive,
      compareSetup_register t .x19 (by simp)]
    rfl
  · rw [(compareSetup_values t).2.2,basic.numerator,size]
  · rw [nextBasic.keep .x18 (by simp [Kept]),size];exact input.nRead
  · rw [nextBasic.keep .x19 (by simp [Kept]),size];exact input.mRead
  · rw [size,nextBasic.wordsA input];exact input.aDigits
  · rw [size,nextBasic.wordsD input];exact input.dDigits

theorem dispatch_after (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start)
    (basic : Basic s t n m negative) (pc : t.pc=pcAt start 10) :
    ∃ u cycles,Cps whole regions t u cycles ∧ cycles≤8*n+8 ∧ Basic s u n m negative ∧
      Compare.Result start (magnitudeA s n) (magnitudeD s m) u := by
  have firstBasic := basic.transfer (lengthLess_data t).mem (fun r _ => (lengthLess_data t).getReg r)
  have firstRun := lengthLess_cps whole start bounded placed regions t pc
  rcases lt_trichotomy n m with small|equal|greater
  · refine ⟨lengthLess t,1,firstRun,by omega,firstBasic,Or.inr (Or.inl ⟨?_,input.a_smaller small⟩)⟩
    rw [lengthLess_pc t start pc,(basic.lengths input).1,(basic.lengths input).2,ite_eq_left small]
  · subst m
    have firstPc : (lengthLess t).pc=pcAt start 11 := by
      rw [lengthLess_pc t start pc,(basic.lengths input).1,(basic.lengths input).2,ite_eq_right (by omega)]
    have secondBasic := firstBasic.transfer (lengthGreater_data (lengthLess t)).mem
      (fun r _ => (lengthGreater_data (lengthLess t)).getReg r)
    have secondPc : (lengthGreater (lengthLess t)).pc=pcAt start 12 := by
      rw [lengthGreater_pc _ start firstPc,(firstBasic.lengths input).1,(firstBasic.lengths input).2,ite_eq_right (by omega)]
    have secondRun := lengthGreater_cps whole start bounded placed regions (lengthLess t) firstPc
    have preparedBasic := secondBasic.transfer (compareSetup_memory _) (fun r apart => compareSetup_register _ r (by simp_all))
    have preparedRun := compareSetup_cps whole start bounded placed regions _ secondPc (compareSetup_safe whole regions _)
    have atCompare := compare_input input secondBasic secondPc
    obtain ⟨u,cycles,run,cost,memory,registers,result⟩ := Compare.complete whole regions start bounded placed (n-1) _ atCompare
    have finalBasic := preparedBasic.transfer memory (fun r apart => registers r (by simp_all))
    have size : n-1+1=n := by have positive := input.nPositive;omega
    rw [size] at cost result
    rw [preparedBasic.wordsA input,preparedBasic.wordsD input] at result
    refine ⟨u,8+cycles,?_,by omega,finalBasic,result⟩
    exact ((firstRun.trans secondRun).trans preparedRun).trans run
  · have firstPc : (lengthLess t).pc=pcAt start 11 := by
      rw [lengthLess_pc t start pc,(basic.lengths input).1,(basic.lengths input).2,ite_eq_right (by omega)]
    have secondBasic := firstBasic.transfer (lengthGreater_data (lengthLess t)).mem
      (fun r _ => (lengthGreater_data (lengthLess t)).getReg r)
    refine ⟨lengthGreater (lengthLess t),2,
      firstRun.trans (lengthGreater_cps whole start bounded placed regions (lengthLess t) firstPc),
      by omega,secondBasic,Or.inr (Or.inr ⟨?_,input.d_smaller greater⟩)⟩
    rw [lengthGreater_pc _ start firstPc,(firstBasic.lengths input).1,(firstBasic.lengths input).2,ite_eq_left greater]

theorem dispatch (input : Input whole regions start s heap n m negative)
    (bounded : start+251<2^40) (placed : Placed whole start) :
    ∃ t cycles,Cps whole regions s t cycles ∧ cycles≤8*n+18 ∧ Basic s t n m negative ∧
      Compare.Result start (magnitudeA s n) (magnitudeD s m) t := by
  obtain ⟨t,cycles,run,bound,basic,result⟩ :=
    dispatch_after input bounded placed (header_basic input) (header_pc s start input.pc)
  exact ⟨t,10+cycles,(header_run input bounded placed).trans run,by omega,basic,result⟩

end HermiteSVP.Lll.Digit32FloorEntry
