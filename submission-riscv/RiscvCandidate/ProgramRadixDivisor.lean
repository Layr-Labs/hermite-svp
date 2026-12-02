import RiscvCandidate.ProgramRadixCommon
import RiscvCandidate.ProgramEstimateMath

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDivSeed (wordNat wordSub wordShift wordReadCount regSetReg regSetMem memSetMem
  regZero pcSet ordinary_load ordinary_store)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private def loadInstructions : List Instr :=
  [.ADDI .x23 .x5 0,.ADDI .x24 .x0 (-1),.SRLI .x24 .x24 32,.ADDI .x7 .x5 (-2),.SLLI .x7 .x7 3,.ADD .x8 .x18 .x7,
    .LD .x14 .x8 16,.LD .x12 .x8 24,.ADDI .x11 .x0 0,.ADDI .x13 .x0 1]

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

private theorem run_load (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1184))
    (readLo : accessValid (s.getReg .x18 + leadingOffset s + 16) 8 = true)
    (readHi : accessValid (s.getReg .x18 + leadingOffset s + 24) 8 = true) :
    Runs Program.image s (loadEnd s) 10 10 := by
  apply ProgramNormalize.run_path loadInstructions [1184,1185,1186,1187,1188,1189,1190,1191,1192,1193] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [loadInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i
    fin_cases i
    · rfl
    · rfl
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
  pc : t.pc = BitVec.ofNat 64 (4096+4*1194)
  divisorLength : t.getReg .x23 = BitVec.ofNat 64 limbs
  offset : t.getReg .x7 = BitVec.ofNat 64 (8*(limbs-2))
  low : t.getReg .x14 = s.getMem (limbAddress (s.getReg .x18) (limbs-2))
  high : t.getReg .x12 = s.getMem (limbAddress (s.getReg .x18) (limbs-1))
  shift : t.getReg .x11 = 0#64
  unit : t.getReg .x13 = 1#64
  mask : t.getReg .x24 = 4294967295#64
  stable : ∀ reg, reg≠.x23 → reg≠.x7 → reg≠.x8 → reg≠.x14 →
    reg≠.x12 → reg≠.x11 → reg≠.x13 → reg≠.x24 → t.getReg reg=s.getReg reg
  memory : ∀ addr, t.getMem addr=s.getMem addr

theorem run_leadingLoad (s : State) (d : Nat) (pc : s.pc = BitVec.ofNat 64 (4096+4*1184))
    (dreg : s.getReg .x5 = BitVec.ofNat 64 d) (lower : 2≤d) (upper : d≤256)
    (safe : SlotSafe (s.getReg .x18)) :
    ∃ t, Runs Program.image s t 10 10 ∧ LeadingResult s t d := by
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
  refine ⟨loadEnd s,run_load s pc loSafe hiSafe,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
  · intro reg h23 h7 h8 h14 h12 h11 h13 h24
    simp [loadEnd,loadInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h23,h7,h8,h14,
      h12,h11,h13,h24]
  · intro address; rfl

private def stageAmount (stage : Fin 5) : Nat :=
  [16,8,4,2,1][stage.val]'(by simpa using stage.isLt)

private def stageStart (stage : Fin 5) : Nat := 1194+4*stage.val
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
  pc : t.pc = BitVec.ofNat 64 (4096+4*1214)
  shift : t.getReg .x11 = BitVec.ofNat 64 (normalizeLeadingDigit top).1
  topWord : t.getReg .x12 = BitVec.ofNat 64 (normalizeLeadingDigit top).2
  stable : ∀ reg, reg≠.x9 → reg≠.x11 → reg≠.x12 → t.getReg reg=s.getReg reg
  memory : ∀ address, t.getMem address=s.getMem address

theorem run_normalizeTop (s : State) (top : Nat)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1194)) (one : s.getReg .x13 = 1#64)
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
  [.ADDI .x13 .x0 32,.SUB .x13 .x13 .x11,.SRL .x14 .x14 .x13,.ADD .x12 .x12 .x14]

private def combineEnd (s : State) : State :=
  combineInstructions.foldl execInstrBr s

private theorem run_combine (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1214)) :
    Runs Program.image s (combineEnd s) 4 4 := by
  apply ProgramNormalize.run_path combineInstructions [1214,1215,1216,1217] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [combineInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

structure DivisorPrefixResult (s t : State) (shift high low : Nat) : Prop where
  pc : t.pc = BitVec.ofNat 64 (4096+4*1218)
  oppositeShift : t.getReg .x13 = BitVec.ofNat 64 (32-shift)
  prefixWord : t.getReg .x12 = BitVec.ofNat 64 (high + low/2^(32-shift))
  stable : ∀ reg, reg≠.x13 → reg≠.x14 → reg≠.x12 → t.getReg reg=s.getReg reg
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
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1214))
    (shiftReg : s.getReg .x11 = BitVec.ofNat 64 shift)
    (highReg : s.getReg .x12 = BitVec.ofNat 64 high)
    (lowReg : s.getReg .x14 = BitVec.ofNat 64 low)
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
        (s.getReg .x14 >>> (((32#64)-s.getReg .x11).toNat%64)) := by
      simp [combineEnd,combineInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
    rw [actual,highReg,shiftWord,lowReg,natural_word_rshift _ _ lowFits smallBits,BitVec.ofNat_add]
  · intro reg h13 h14 h12
    simp [combineEnd,combineInstructions,execInstrBr,MachineState.getReg_setPC,regSetReg,h13,h14,h12]
  · intro address; rfl

end HermiteSVP.RiscvCandidate.RadixDivision
