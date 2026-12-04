import RiscvCandidate.ProgramEstimateCommon
import RiscvCandidate.ProgramEstimateMath
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.QuotientEstimate

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift wordReadCount regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def widthInstructions (short : Bool) : List Instr :=
  [.SRLI .x6 .x20 5,.BLTU .x6 .x5 448] ++
    if short then [] else [.ADDI .x7 .x5 1,.BLTU .x7 .x6 440]
private def widthEnd (s : State) (short : Bool) : State := (widthInstructions short).foldl execInstrBr s

private theorem width_conditions {n d : Nat} (nRoom : n≤256) (dRoom : d≤256) :
    (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 d) = decide (n<d) ∧
    (BitVec.ofNat 64 (d+1)).ult (BitVec.ofNat 64 n) = decide (d+1<n) := by
  have nFits : n<2^64 := by omega
  have dFits : d<2^64 := by omega
  have addFits : d+1<2^64 := by omega
  simp [BitVec.ult,wordNat nFits,wordNat dFits,wordNat addFits]

private theorem run_width (s : State) (n d : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1068))
    (nreg : s.getReg .x20 = BitVec.ofNat 64 (32*n))
    (dreg : s.getReg .x5 = BitVec.ofNat 64 d)
    (nRoom : n≤256) (dRoom : d≤256) :
    Runs Program.image s (widthEnd s (decide (n<d)))
      (if n<d then 2 else 4) (if n<d then 2 else 4) := by
  have nWord : s.getReg .x20 >>> (5:Nat) = BitVec.ofNat 64 n := by
    rw [nreg,wordReadCount nRoom]
  have pair := width_conditions nRoom dRoom
  by_cases short : n<d
  · simp only [short,decide_true,if_pos]
    apply ProgramNormalize.run_path (widthInstructions true) [1068,1069] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [widthInstructions,execInstrBr,pcSet,pc]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
  · simp only [short,decide_false,if_neg]
    apply ProgramNormalize.run_path (widthInstructions false) [1068,1069,1070,1071] s rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [widthInstructions,execInstrBr,pcSet,pc,signExtend13,
        MachineState.getReg_setPC,regSetReg,nWord,dreg,pair.1,short]
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl

private theorem width_fields (s : State) (n d : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1068))
    (nreg : s.getReg .x20 = BitVec.ofNat 64 (32*n))
    (dreg : s.getReg .x5 = BitVec.ofNat 64 d)
    (nRoom : n≤256) (dRoom : d≤256) :
    let t := widthEnd s (decide (n<d))
    t.pc = BitVec.ofNat 64 (4096+4*(if n<d ∨ d+1<n then 1181 else 1072)) ∧
    t.getReg .x6 = BitVec.ofNat 64 n ∧
    (∀ reg, reg≠.x6 → reg≠.x7 → t.getReg reg = s.getReg reg) ∧
    (∀ address, t.getMem address=s.getMem address) := by
  have nWord : s.getReg .x20 >>> (5:Nat) = BitVec.ofNat 64 n := by
    rw [nreg,wordReadCount nRoom]
  have pair := width_conditions nRoom dRoom
  have sum : BitVec.ofNat 64 d+1#64=BitVec.ofNat 64 (d+1) := by
    rw [BitVec.ofNat_add]
  have second : (BitVec.ofNat 64 d + 1#64).ult (BitVec.ofNat 64 n) = decide (d+1<n) := by
    rw [sum,pair.2]
  by_cases short : n<d <;> by_cases long : d+1<n <;>
    simp [widthEnd,widthInstructions,short,long,execInstrBr,pcSet,pc,signExtend12,signExtend13,
      MachineState.getReg_setPC,MachineState.getMem_setReg,MachineState.getMem_setPC,
      regSetReg,nWord,dreg,pair.1,second]
  all_goals intro reg h6 h7; simp [h6,h7]

structure WidthResult (s t : State) (n d : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(if n<d ∨ d+1<n then 1181 else 1072))
  numLength : t.getReg .x6 = BitVec.ofNat 64 n
  regs : ∀ reg, reg≠.x6 → reg≠.x7 → t.getReg reg = s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_widthGuard (s : State) (n d : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1068))
    (nreg : s.getReg .x20 = BitVec.ofNat 64 (32*n))
    (dreg : s.getReg .x5 = BitVec.ofNat 64 d)
    (nRoom : n≤256) (dRoom : d≤256) :
    ∃ ready steps, Runs Program.image s ready steps steps ∧
      steps = (if n<d then 2 else 4) ∧ WidthResult s ready n d := by
  obtain ⟨target,length,regs,memory⟩ := width_fields s n d pc nreg dreg nRoom dRoom
  exact ⟨_,_,run_width s n d pc nreg dreg nRoom dRoom,rfl,target,length,regs,memory⟩

private def loadInstructions : List Instr :=
  [.ADDI .x23 .x5 0,.ADDI .x7 .x5 (-2),.SLLI .x7 .x7 3,.ADD .x8 .x18 .x7,
    .LD .x27 .x8 16,.LD .x12 .x8 24,.ADDI .x11 .x0 0,.ADDI .x13 .x0 1]

private def loadEnd (s : State) : State := loadInstructions.foldl execInstrBr s
private def leadingOffset (s : State) : Word := (s.getReg .x5 + signExtend12 (-2)) <<< (3:Nat)

private theorem leadingOffset_eq (s : State) (d : Nat) (lower : 2≤d) (upper : d≤256)
    (length : s.getReg .x5 = BitVec.ofNat 64 d) :
    leadingOffset s = BitVec.ofNat 64 (8*(d-2)) := by
  unfold leadingOffset
  rw [length]
  rw [show signExtend12 (-2) = -BitVec.ofNat 64 2 by decide,← BitVec.sub_eq_add_neg,
    wordSub lower (by omega),wordShift]
  congr 1
  omega

private theorem adjacent_limb_address (base : Word) (i : Nat) :
    base+BitVec.ofNat 64 (8*i)+16=limbAddress base i ∧
    base+BitVec.ofNat 64 (8*i)+24=limbAddress base (i+1) := by
  unfold limbAddress
  constructor
  · change base+BitVec.ofNat 64 (8*i)+BitVec.ofNat 64 16 = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_comm (8*i) 16]
  · change base+BitVec.ofNat 64 (8*i)+BitVec.ofNat 64 24 = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2
    omega

private theorem run_load (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1072))
    (readLo : accessValid (s.getReg .x18 + leadingOffset s + 16) 8 = true)
    (readHi : accessValid (s.getReg .x18 + leadingOffset s + 24) 8 = true) :
    Runs Program.image s (loadEnd s) 8 8 := by
  apply ProgramNormalize.run_path loadInstructions [1072,1073,1074,1075,1076,1077,1078,1079] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [loadInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · apply ordinary_load
      simpa [loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12,
        leadingOffset] using readLo
    · apply ordinary_load
      simpa [loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,signExtend12,
        leadingOffset] using readHi
    · rfl
    · rfl
  · intro i; fin_cases i <;> rfl

structure LeadingResult (s t : State) (limbs : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1080)
  divisorLength : t.getReg .x23 = BitVec.ofNat 64 limbs
  offset : t.getReg .x7 = BitVec.ofNat 64 (8*(limbs-2))
  low : t.getReg .x27 = s.getMem (limbAddress (s.getReg .x18) (limbs-2))
  high : t.getReg .x12 = s.getMem (limbAddress (s.getReg .x18) (limbs-1))
  shift : t.getReg .x11 = 0#64
  unit : t.getReg .x13 = 1#64
  stable : ∀ reg, reg≠.x23 → reg≠.x7 → reg≠.x8 → reg≠.x27 →
    reg≠.x12 → reg≠.x11 → reg≠.x13 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_leadingLoad (s : State) (d : Nat) (pc : s.pc = BitVec.ofNat 64 (4096+4*1072))
    (dreg : s.getReg .x5 = BitVec.ofNat 64 d) (lower : 2≤d) (upper : d≤256)
    (safe : SlotSafe (s.getReg .x18)) :
    ∃ t, Runs Program.image s t 8 8 ∧ LeadingResult s t d := by
  have offset := leadingOffset_eq s d lower upper dreg
  have addresses := adjacent_limb_address (s.getReg .x18) (d-2)
  have same : d-2+1=d-1 := by omega
  rw [same] at addresses
  have loSafe : accessValid (s.getReg .x18 + leadingOffset s + 16) 8 = true := by
    rw [offset,addresses.1]
    exact slotLimb_access safe _ (by unfold Program.limbCapacity; omega)
  have hiSafe : accessValid (s.getReg .x18 + leadingOffset s + 24) 8 = true := by
    rw [offset,addresses.2]
    exact slotLimb_access safe _ (by unfold Program.limbCapacity; omega)
  refine ⟨loadEnd s,run_load s pc loSafe hiSafe,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [loadEnd,loadInstructions,execInstrBr,pcSet,pc]
  · simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,dreg,signExtend12]
  · change (loadEnd s).getReg .x7 = _
    simpa [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,leadingOffset] using offset
  · rw [← addresses.1,← offset]
    simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,MachineState.getMem_setPC,
      MachineState.getMem_setReg,regSetReg,leadingOffset,signExtend12]
  · rw [← addresses.2,← offset]
    simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,MachineState.getMem_setPC,
      MachineState.getMem_setReg,regSetReg,leadingOffset,signExtend12]
  · simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
  · simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
  · intro reg h23 h7 h8 h27 h12 h11 h13
    simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h23,h7,h8,h27,
      h12,h11,h13]
  · intro address; rfl

private def stageAmount (stage : Fin 5) : Nat :=
  [16,8,4,2,1][stage.val]'(by simpa using stage.isLt)

private def stageStart (stage : Fin 5) : Nat := 1080+4*stage.val
private def stageLimit (stage : Fin 5) : Word := BitVec.ofNat 64 (2^(32-stageAmount stage))

private def stageInstructions (stage : Fin 5) (small : Bool) : List Instr :=
  [.SLLI .x9 .x13 (BitVec.ofNat 6 (32-stageAmount stage)),.BGEU .x12 .x9 12] ++
    if small then [.SLLI .x12 .x12 (BitVec.ofNat 6 (stageAmount stage)),
      .ADDI .x11 .x11 (BitVec.ofNat 12 (stageAmount stage))] else []

private def stageEnd (s : State) (stage : Fin 5) (small : Bool) : State :=
  (stageInstructions stage small).foldl execInstrBr s

private theorem run_stage (s : State) (phase : Fin 5) (small : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*stageStart phase))
    (one : s.getReg .x13 = 1#64)
    (compare : (s.getReg .x12).ult (stageLimit phase) = small) :
    Runs Program.image s (stageEnd s phase small)
      (stageInstructions phase small).length (stageInstructions phase small).length := by
  apply ProgramNormalize.run_path _ (List.range' (stageStart phase) (stageInstructions phase small).length) _ (by simp)
  · intro i; fin_cases phase <;> cases small <;> fin_cases i <;> rfl
  · intro i
    fin_cases phase <;> cases small <;> simp [stageLimit,stageAmount] at compare
    all_goals fin_cases i <;>
      simp [stageInstructions,stageStart,stageLimit,stageAmount,pc,execInstrBr,pcSet,one,compare,
        MachineState.getReg_setPC,regSetReg,signExtend13]
  · intro i; fin_cases phase <;> cases small <;> fin_cases i <;>
      norm_num [stageStart,List.range',stageInstructions]
  · intro i; fin_cases phase <;> cases small <;> fin_cases i <;> rfl
  · intro i; fin_cases phase <;> cases small <;> fin_cases i <;> rfl

structure NormalizeStageResult (s t : State) (phase : Fin 5) (small : Bool) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(stageStart phase+4))
  shift : t.getReg .x11 = if small then s.getReg .x11+BitVec.ofNat 64 (stageAmount phase) else s.getReg .x11
  top : t.getReg .x12 = if small then s.getReg .x12 <<< stageAmount phase else s.getReg .x12
  stable : ∀ reg, reg≠.x9 → reg≠.x11 → reg≠.x12 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

private theorem stage_fields (s : State) (phase : Fin 5) (small : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*stageStart phase))
    (one : s.getReg .x13 = 1#64)
    (compare : (s.getReg .x12).ult (stageLimit phase) = small) :
    NormalizeStageResult s (stageEnd s phase small) phase small := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · fin_cases phase <;> cases small <;> simp [stageLimit,stageAmount] at compare <;>
      simp [stageEnd,stageInstructions,stageStart,stageLimit,
      stageAmount,execInstrBr,pcSet,pc,one,compare,MachineState.getReg_setPC,regSetReg,signExtend13]
  · fin_cases phase <;> cases small <;> simp [stageLimit,stageAmount] at compare <;>
      simp [stageEnd,stageInstructions,stageStart,stageLimit,
      stageAmount,execInstrBr,pcSet,pc,one,compare,MachineState.getReg_setPC,regSetReg,signExtend12]
  · fin_cases phase <;> cases small <;> simp [stageLimit,stageAmount] at compare <;>
      simp [stageEnd,stageInstructions,stageStart,stageLimit,
      stageAmount,execInstrBr,pcSet,pc,one,compare,MachineState.getReg_setPC,regSetReg]
  · intro reg h9 h11 h12
    fin_cases phase <;> cases small <;> simp [stageLimit,stageAmount] at compare <;>
      simp [stageEnd,stageInstructions,stageStart,stageLimit,
      stageAmount,execInstrBr,pcSet,pc,one,compare,MachineState.getReg_setPC,regSetReg,h9,h11,h12]
  · intro address
    fin_cases phase <;> cases small <;> simp [stageLimit,stageAmount] at compare <;>
      simp [stageEnd,stageInstructions,stageStart,stageLimit,
      stageAmount,execInstrBr,pcSet,pc,one,compare,MachineState.getReg_setPC,regSetReg,
      MachineState.getMem_setPC,MachineState.getMem_setReg]

theorem run_normalizeStage (s : State) (phase : Fin 5) (small : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*stageStart phase)) (one : s.getReg .x13 = 1#64)
    (compare : (s.getReg .x12).ult (stageLimit phase) = small) :
    ∃ t steps, Runs Program.image s t steps steps ∧ steps ≤ 4 ∧ NormalizeStageResult s t phase small := by
  refine ⟨_,_,run_stage s phase small pc one compare,?_,stage_fields s phase small pc one compare⟩
  cases small <;> simp [stageInstructions]

structure MathStageResult (s t : State) (phase : Fin 5) (input : Nat × Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(stageStart phase+4))
  shift : t.getReg .x11 = BitVec.ofNat 64 (normalizeStage (stageAmount phase) input).1
  top : t.getReg .x12 = BitVec.ofNat 64 (normalizeStage (stageAmount phase) input).2
  stable : ∀ reg, reg≠.x9 → reg≠.x11 → reg≠.x12 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_mathStage (s : State) (phase : Fin 5) (input : Nat×Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*stageStart phase)) (one : s.getReg .x13=1#64)
    (initialShift : s.getReg .x11 = BitVec.ofNat 64 input.1)
    (initialTop : s.getReg .x12 = BitVec.ofNat 64 input.2) (topFits : input.2<2^32) :
    ∃ t steps, Runs Program.image s t steps steps ∧ steps≤4 ∧ MathStageResult s t phase input := by
  let small := decide (input.2<2^(32-stageAmount phase))
  have thresholdRoom : 2^(32-stageAmount phase) < 2^64 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have topRoom : input.2<2^64 := topFits.trans (by decide)
  have compare : (s.getReg .x12).ult (stageLimit phase)=small := by
    rw [initialTop,stageLimit,BitVec.ult,wordNat topRoom,wordNat thresholdRoom]
  obtain ⟨finish,steps,run,cost,endStage⟩ := run_normalizeStage s phase small pc one compare
  refine ⟨finish,steps,run,cost,endStage.pc,?_,?_,endStage.stable,endStage.memory⟩
  · rw [endStage.shift,initialShift]
    by_cases h : input.2<2^(32-stageAmount phase)
    · simp only [small,h,decide_true,if_true,normalizeStage]
      rw [BitVec.ofNat_add]
    · simp [small,h,normalizeStage]
  · rw [endStage.top,initialTop]
    by_cases h : input.2<2^(32-stageAmount phase)
    · simp only [small,h,decide_true,if_true,normalizeStage]
      exact wordShift _ _
    · simp [small,h,normalizeStage]

structure NormalizedTopResult (s t : State) (top : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1100)
  shift : t.getReg .x11 = BitVec.ofNat 64 (normalizeLeadingDigit top).1
  topWord : t.getReg .x12 = BitVec.ofNat 64 (normalizeLeadingDigit top).2
  stable : ∀ reg, reg≠.x9 → reg≠.x11 → reg≠.x12 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_normalizeTop (s : State) (top : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1080)) (one : s.getReg .x13 = 1#64)
    (zeroShift : s.getReg .x11 = 0#64) (topWord : s.getReg .x12 = BitVec.ofNat 64 top)
    (positive : 0<top) (fits : top<2^32) :
    ∃ t steps, Runs Program.image s t steps steps ∧ steps≤20 ∧ NormalizedTopResult s t top := by
  let a := normalizeStage 16 (0,top)
  let b := normalizeStage 8 a
  let c := normalizeStage 4 b
  let d := normalizeStage 2 c
  have ha := normalizeStage_width 16 (0,top) (by decide) (Nat.succ_le_of_lt positive) fits
  have hb := normalizeStage_width 8 a (by decide) ha.1 ha.2.1
  have hc := normalizeStage_width 4 b (by decide) hb.1 hb.2.1
  have hd := normalizeStage_width 2 c (by decide) hc.1 hc.2.1
  obtain ⟨sa,ca,ra,ba,pa⟩ := run_mathStage s ⟨0,by decide⟩ (0,top) pc one zeroShift topWord fits
  have oa := (pa.stable .x13 (by decide) (by decide) (by decide)).trans one
  obtain ⟨sb,cb,rb,bb,pb⟩ := run_mathStage sa ⟨1,by decide⟩ a pa.pc oa pa.shift pa.top ha.2.1
  have ob := (pb.stable .x13 (by decide) (by decide) (by decide)).trans oa
  obtain ⟨sc,cc,rc,bc,pc'⟩ := run_mathStage sb ⟨2,by decide⟩ b pb.pc ob pb.shift pb.top hb.2.1
  have oc := (pc'.stable .x13 (by decide) (by decide) (by decide)).trans ob
  obtain ⟨sd,cd,rd,bd,pd⟩ := run_mathStage sc ⟨3,by decide⟩ c pc'.pc oc pc'.shift pc'.top hc.2.1
  have od := (pd.stable .x13 (by decide) (by decide) (by decide)).trans oc
  obtain ⟨finish,ce,re,be,pe⟩ := run_mathStage sd ⟨4,by decide⟩ d pd.pc od pd.shift pd.top hd.2.1
  refine ⟨finish,_,(((ra.thenDo rb).thenDo rc).thenDo rd).thenDo re,by omega,pe.pc,pe.shift,pe.top,?_,?_⟩
  · intro reg h9 h11 h12
    exact (pe.stable reg h9 h11 h12).trans ((pd.stable reg h9 h11 h12).trans
      ((pc'.stable reg h9 h11 h12).trans ((pb.stable reg h9 h11 h12).trans (pa.stable reg h9 h11 h12))))
  · intro address
    exact (pe.memory address).trans ((pd.memory address).trans
      ((pc'.memory address).trans ((pb.memory address).trans (pa.memory address))))

private def combineInstructions : List Instr :=
  [.ADDI .x9 .x0 32,.SUB .x9 .x9 .x11,.SRL .x27 .x27 .x9,.ADD .x12 .x12 .x27]

private def combineEnd (s : State) : State :=
  combineInstructions.foldl execInstrBr s

private theorem run_combine (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1100)) :
    Runs Program.image s (combineEnd s) 4 4 := by
  apply ProgramNormalize.run_path combineInstructions [1100,1101,1102,1103] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [combineInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

structure DivisorPrefixResult (s t : State) (shift high low : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1104)
  oppositeShift : t.getReg .x9 = BitVec.ofNat 64 (32-shift)
  prefixWord : t.getReg .x12 = BitVec.ofNat 64 (high + low/2^(32-shift))
  stable : ∀ reg, reg≠.x9 → reg≠.x27 → reg≠.x12 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

private theorem natural_word_rshift (value bits : Nat) (smallValue : value<2^64) (smallBits : bits<64) :
    BitVec.ofNat 64 value >>> ((BitVec.ofNat 64 bits).toNat%64) =
      BitVec.ofNat 64 (value/2^bits) := by
  have bitsWord := wordNat (smallBits.trans (by decide : (64:Nat)<2^64))
  have result := wordNat ((Nat.div_le_self value (2^bits)).trans_lt smallValue)
  rw [bitsWord,Nat.mod_eq_of_lt smallBits]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,wordNat smallValue,Nat.shiftRight_eq_div_pow,result]

theorem run_divisorPrefix (s : State) (shift high low : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1100))
    (shiftReg : s.getReg .x11 = BitVec.ofNat 64 shift)
    (highReg : s.getReg .x12 = BitVec.ofNat 64 high)
    (lowReg : s.getReg .x27 = BitVec.ofNat 64 low)
    (shiftBound : shift≤31) (lowBound : low<2^32) :
    ∃ t, Runs Program.image s t 4 4 ∧ DivisorPrefixResult s t shift high low := by
  have shiftWord : (32#64)-s.getReg .x11 = BitVec.ofNat 64 (32-shift) := by
    rw [shiftReg]
    exact wordSub (shiftBound.trans (by decide)) (by decide)
  have smallBits : 32-shift<64 := by omega
  have lowFits : low<2^64 := lowBound.trans (by decide)
  refine ⟨_,run_combine s pc,?_,?_,?_,?_,?_⟩
  · simp [combineEnd,combineInstructions,execInstrBr,pcSet,pc]
  · simpa [combineEnd,combineInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,
      signExtend12] using shiftWord
  · have actual : (combineEnd s).getReg .x12 = s.getReg .x12 +
        (s.getReg .x27 >>> (((32#64)-s.getReg .x11).toNat%64)) := by
      simp [combineEnd,combineInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
    rw [actual,highReg,shiftWord,lowReg,natural_word_rshift _ _ lowFits smallBits,BitVec.ofNat_add]
  · intro reg h9 h27 h12
    simp [combineEnd,combineInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h9,h27,h12]
  · intro address; rfl

private def prefixReadInstructions (extra : Bool) : List Instr :=
  [.ADD .x8 .x17 .x7,.LD .x13 .x8 16,.LD .x14 .x8 24,.ADDI .x22 .x0 0,.BEQ .x6 .x23 16] ++
    if extra then [.LD .x22 .x8 32,.SRL .x15 .x22 .x9,.BNE .x15 .x0 280] else []

private def prefixReadEnd (s : State) (extra : Bool) : State :=
  (prefixReadInstructions extra).foldl execInstrBr s

def extraWord (s : State) (extra : Bool) : Word :=
  if extra then s.getMem (s.getReg .x17+s.getReg .x7+32) else 0#64

abbrev rejectsOverflow (s : State) (extra : Bool) : Prop :=
  extraWord s extra >>> ((s.getReg .x9).toNat % 64) ≠ 0#64

private theorem run_prefixRead (s : State) (extra : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1104))
    (len : (s.getReg .x6 ≠ s.getReg .x23) ↔ extra=true)
    (low : accessValid (s.getReg .x17+s.getReg .x7+16) 8 = true)
    (middle : accessValid (s.getReg .x17+s.getReg .x7+24) 8 = true)
    (high : extra=true → accessValid (s.getReg .x17+s.getReg .x7+32) 8 = true) :
    Runs Program.image s (prefixReadEnd s extra) (prefixReadInstructions extra).length
      (prefixReadInstructions extra).length := by
  apply ProgramNormalize.run_path _ (List.range' 1104 (prefixReadInstructions extra).length) _ (by simp)
  · intro i; cases extra <;> fin_cases i <;> rfl
  · intro i
    have equal : extra=false → s.getReg .x6=s.getReg .x23 := by
      intro h
      by_contra! differs
      have := len.mp differs
      simp [h] at this
    have unequal : extra=true → s.getReg .x6≠s.getReg .x23 := len.mpr
    cases extra <;> fin_cases i <;>
      simp [prefixReadInstructions,execInstrBr,pcSet,pc,regZero,regSetReg,
        MachineState.getReg_setPC,signExtend12,signExtend13,beq_iff_eq,equal,unequal]
  · intro i; cases extra <;> fin_cases i <;> norm_num [List.range',prefixReadInstructions]
  · intro i
    cases extra
    · fin_cases i
      · rfl
      · apply ordinary_load
        simpa [prefixReadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12] using low
      · apply ordinary_load
        simpa [prefixReadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12] using middle
      · rfl
      · rfl
    · fin_cases i
      · rfl
      · apply ordinary_load
        simpa [prefixReadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12] using low
      · apply ordinary_load
        simpa [prefixReadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,signExtend12] using middle
      · rfl
      · rfl
      · apply ordinary_load
        have different := len.mpr rfl
        simpa [prefixReadInstructions,execInstrBr,regSetReg,MachineState.getReg_setPC,
          signExtend12,signExtend13,beq_iff_eq,different] using high rfl
      · rfl
      · rfl
  · intro i; cases extra <;> fin_cases i <;> rfl

structure NumeratorPrefixDigitsResult (s t : State) (extra : Bool) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(if rejectsOverflow s extra then 1181 else 1112))
  low : t.getReg .x13 = s.getMem (s.getReg .x17+s.getReg .x7+16)
  middle : t.getReg .x14 = s.getMem (s.getReg .x17+s.getReg .x7+24)
  high : t.getReg .x22 = extraWord s extra
  stable : ∀ reg, reg≠.x8 → reg≠.x13 → reg≠.x14 → reg≠.x22 → reg≠.x15 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

private theorem prefixRead_fields (s : State) (extra : Bool)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1104))
    (len : (s.getReg .x6 ≠ s.getReg .x23) ↔ extra=true) :
    NumeratorPrefixDigitsResult s (prefixReadEnd s extra) extra := by
  have equal : extra=false → s.getReg .x6=s.getReg .x23 := by
    intro h
    by_contra! differs
    have := len.mp differs
    simp [h] at this
  have unequal : extra=true → s.getReg .x6≠s.getReg .x23 := len.mpr
  cases extra
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals simp [prefixReadEnd,prefixReadInstructions,extraWord,rejectsOverflow,
      execInstrBr,pcSet,pc,regZero,regSetReg,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12,signExtend13,beq_iff_eq,equal]
    all_goals intro reg h8 h13 h14 h22 h15; simp [h8,h13,h14,h22,h15]
  · have different := unequal rfl
    by_cases overflow : (s.getMem (s.getReg .x17+s.getReg .x7+32#64) >>>
          ((s.getReg .x9).toNat % 64)) ≠ 0#64 <;>
      refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals simp [prefixReadEnd,prefixReadInstructions,extraWord,rejectsOverflow,overflow,
      execInstrBr,pcSet,pc,regZero,regSetReg,MachineState.getReg_setPC,
      MachineState.getMem_setPC,MachineState.getMem_setReg,signExtend12,signExtend13,
      beq_iff_eq,bne_iff_ne,different]
    all_goals intro reg h8 h13 h14 h22 h15; simp [h8,h13,h14,h22,h15]

theorem run_numeratorPrefixDigits (s : State) (extra : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1104))
    (len : (s.getReg .x6 ≠ s.getReg .x23) ↔ extra=true)
    (low : accessValid (s.getReg .x17+s.getReg .x7+16) 8 = true)
    (middle : accessValid (s.getReg .x17+s.getReg .x7+24) 8 = true)
    (high : extra=true → accessValid (s.getReg .x17+s.getReg .x7+32) 8 = true) :
    ∃ t steps, Runs Program.image s t steps steps ∧ steps≤8 ∧ NumeratorPrefixDigitsResult s t extra := by
  refine ⟨_,_,run_prefixRead s extra pc len low middle high,?_,prefixRead_fields s extra pc len⟩
  cases extra <;> simp [prefixReadInstructions]

private def packInstructions : List Instr :=
  [.SLLI .x15 .x22 32,.ADD .x15 .x15 .x14,.SLL .x15 .x15 .x11,.SRL .x13 .x13 .x9,.ADD .x15 .x15 .x13]

private def packEnd (s : State) : State := packInstructions.foldl execInstrBr s

private theorem run_pack (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1112)) :
    Runs Program.image s (packEnd s) 5 5 := by
  apply ProgramNormalize.run_path packInstructions [1112,1113,1114,1115,1116] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [packInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

structure NumeratorPrefixResult (s t : State) (upper middle lowerDigit shift : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1117)
  prefixWord : t.getReg .x15 =
    BitVec.ofNat 64 ((2^32*upper+middle)*2^shift+lowerDigit/2^(32-shift))
  stable : ∀ reg, reg≠.x13 → reg≠.x15 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_numeratorPrefix (s : State) (upper middle lowerDigit shift : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1112)) (shiftBound : shift≤31)
    (lowerBound : lowerDigit<2^32) (sreg : s.getReg .x11=BitVec.ofNat 64 shift)
    (rreg : s.getReg .x9=BitVec.ofNat 64 (32-shift))
    (uword : s.getReg .x22=BitVec.ofNat 64 upper)
    (mword : s.getReg .x14=BitVec.ofNat 64 middle)
    (lword : s.getReg .x13=BitVec.ofNat 64 lowerDigit) :
    ∃ t, Runs Program.image s t 5 5 ∧ NumeratorPrefixResult s t upper middle lowerDigit shift := by
  have natS : (BitVec.ofNat 64 shift).toNat=shift := wordNat (by omega)
  have lowerRoom : lowerDigit<2^64 := lowerBound.trans (by decide)
  have reverseRoom : 32-shift<64 := by omega
  refine ⟨_,run_pack s pc,?_,?_,?_,?_⟩
  · simp [packEnd,packInstructions,execInstrBr,pcSet,pc]
  · have fields : (packEnd s).getReg .x15 =
        (((s.getReg .x22 <<< (32:Nat))+s.getReg .x14) <<< ((s.getReg .x11).toNat%64)) +
          (s.getReg .x13 >>> ((s.getReg .x9).toNat%64)) := by
      simp [packEnd,packInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg]
    rw [fields,uword,mword,lword,wordShift,← BitVec.ofNat_add,sreg,natS,Nat.mod_eq_of_lt (by omega : shift<64),
      wordShift,rreg,natural_word_rshift _ _ lowerRoom reverseRoom,← BitVec.ofNat_add]
    congr 1
    ring
  · intro reg x13 x15
    simp [packEnd,packInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,x13,x15]
  · intro address; rfl

private def estimateDiv (s : State) : State := execInstrBr s (.DIVU .x21 .x15 .x12)
private def estimateGuardInstructions : List Instr :=
  [.ADDI .x13 .x0 1,.SLLI .x13 .x13 31,.BGEU .x21 .x13 244]
private def estimateGuardEnd (s : State) : State := estimateGuardInstructions.foldl execInstrBr s

private theorem run_wordDivide (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1117)) :
    Runs Program.image s (estimateDiv s) 1 4 :=
  Runs.ordinary (fetch_fast Program.image s 1117 _ (by decide) pc (by rfl)) (by rfl)

private theorem run_checkEstimate (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*1118)) :
    Runs Program.image s (estimateGuardEnd s) 3 3 := by
  apply ProgramNormalize.run_path estimateGuardInstructions [1118,1119,1120] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [estimateGuardInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

structure EstimateResult (s t : State) (q : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*(if q<2^31 then 1121 else 1181))
  quotient : t.getReg .x21 = BitVec.ofNat 64 q
  stable : ∀ reg, reg≠.x21 → reg≠.x13 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_wordEstimate (s : State) (n d : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1117))
    (numerator : s.getReg .x15=BitVec.ofNat 64 n)
    (divisor : s.getReg .x12=BitVec.ofNat 64 d)
    (numRoom : n<2^64) (denRoom : d<2^64) (positive : 0<d) :
    ∃ t, Runs Program.image s t 4 7 ∧ EstimateResult s t (n/d) := by
  let divided := estimateDiv s
  have atGuard : divided.pc=BitVec.ofNat 64 (4096+4*1118) := by
    simp [divided,estimateDiv,execInstrBr,pcSet,pc]
  have den : 0<(s.getReg .x12).toNat := by rwa [divisor,wordNat denRoom]
  have value := (packedWord_divrem (s.getReg .x15) (s.getReg .x12) den).1
  rw [numerator,divisor,wordNat numRoom,wordNat denRoom] at value
  have ofNatQ : rv64_divu (s.getReg .x15) (s.getReg .x12)=BitVec.ofNat 64 (n/d) := by
    apply BitVec.eq_of_toNat_eq
    rw [numerator,divisor,value,wordNat ((Nat.div_le_self n d).trans_lt numRoom)]
  have cond : (BitVec.ofNat 64 (n/d)).ult 2147483648#64=decide (n/d<2^31) := by
    unfold BitVec.ult
    rw [wordNat ((Nat.div_le_self n d).trans_lt numRoom)]
    rfl
  refine ⟨_,(run_wordDivide s pc).thenDo (run_checkEstimate divided atGuard),?_,?_,?_,?_⟩
  · by_cases guard : n/d < 2147483648 <;>
      simp [estimateGuardEnd,estimateGuardInstructions,divided,estimateDiv,execInstrBr,pcSet,pc,
        MachineState.getReg_setPC,regSetReg,regZero,signExtend12,signExtend13,ofNatQ,cond,guard,Nat.not_le_of_lt,Nat.le_of_not_gt]
  · by_cases guard : n/d < 2147483648 <;>
      simp [estimateGuardEnd,estimateGuardInstructions,divided,estimateDiv,execInstrBr,pcSet,
        MachineState.getReg_setPC,regSetReg,regZero,signExtend12,signExtend13,ofNatQ,cond,guard,Nat.not_le_of_lt,Nat.le_of_not_gt]
  · intro reg h21 h13
    by_cases guard : n/d < 2147483648 <;>
      simp [estimateGuardEnd,estimateGuardInstructions,divided,estimateDiv,execInstrBr,pcSet,
        MachineState.getReg_setPC,regSetReg,regZero,signExtend12,signExtend13,ofNatQ,cond,guard,Nat.not_le_of_lt,Nat.le_of_not_gt,h21,h13]
  · intro address
    by_cases guard : n/d < 2147483648 <;>
      simp [estimateGuardEnd,estimateGuardInstructions,divided,estimateDiv,execInstrBr,pcSet,
        MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
        regSetReg,regZero,signExtend12,signExtend13,ofNatQ,cond,guard,Nat.not_le_of_lt,Nat.le_of_not_gt]

end HermiteSVP.RiscvCandidate.QuotientEstimate
