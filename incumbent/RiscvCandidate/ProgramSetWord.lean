import RiscvCandidate.ProgramNormalize
import RiscvCandidate.LimbCapacity

/-! Actual machine blocks for converting a signed 64-bit word to canonical
32-bit limbs. The fixed image initializes both low limb cells, including zero. -/
namespace HermiteSVP.RiscvCandidate.ProgramSetWord
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

@[local simp] theorem reg_setMem (state : State) (address value : BitVec 64) (reg : Reg) :
    (state.setMem address value).getReg reg=state.getReg reg := by cases reg <;> rfl
@[local simp] theorem reg_setReg (state : State) (dst reg : Reg) (value : BitVec 64) :
    (state.setReg dst value).getReg reg=
      if dst=.x0 then state.getReg reg else if reg=dst then value else state.getReg reg := by
  cases dst <;> cases reg <;> rfl
@[local simp] theorem mem_setMem (state : State) (address value location : BitVec 64) :
    (state.setMem address value).getMem location=
      if location=address then value else state.getMem location := by
  simp [MachineState.setMem,MachineState.getMem]

@[local simp] theorem reg_zero (state : State) : state.getReg .x0=0#64 := rfl
@[local simp] theorem pc_setPC (state : State) (value : BitVec 64) : (state.setPC value).pc=value := rfl

def prefixInstructions (negative : Bool) : List Instr :=
  [.ADDI .x5 .x0 0,.BGE .x11 .x0 12] ++ (if negative then [.ADDI .x5 .x0 1,.SUB .x11 .x0 .x11] else [])
def prefixPositions (negative : Bool) : List Nat :=
  [534,535] ++ (if negative then [536,537] else [])
def prefixEnd (state : State) (negative : Bool) : State :=
  (prefixInstructions negative).foldl execInstrBr state

theorem run_prefix (state : State) (negative : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*534))
    (sign : (state.getReg .x11).slt (0#64)=negative) :
    Runs Program.image state (prefixEnd state negative)
      (prefixInstructions negative).length (prefixInstructions negative).length := by
  have raw : (state.regs .x11).slt (0#64)=negative := sign
  apply run_path (prefixInstructions negative) (prefixPositions negative) state (by cases negative <;> rfl)
  · intro i;cases negative <;> fin_cases i <;> rfl
  · intro i;cases negative <;> fin_cases i <;>
      simp [prefixInstructions,prefixPositions,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,raw,pc]
  · intro i;cases negative <;> fin_cases i <;> simp [prefixPositions]
  · intro i;cases negative <;> fin_cases i <;> rfl
  · intro i;cases negative <;> fin_cases i <;> rfl

theorem prefixEnd_fields (state : State) (negative : Bool)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*534))
    (sign : (state.getReg .x11).slt (0#64)=negative) :
    (prefixEnd state negative).pc=BitVec.ofNat 64 (4096+4*538) ∧
    (prefixEnd state negative).getReg .x5=(if negative then 1#64 else 0#64) ∧
    (prefixEnd state negative).getReg .x11=(if negative then -state.getReg .x11 else state.getReg .x11) ∧
    (∀ address,(prefixEnd state negative).getMem address=state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x5 → reg≠.x11 → (prefixEnd state negative).getReg reg=state.getReg reg) := by
  have raw : (state.regs .x11).slt (0#64)=negative := sign
  cases negative <;> simp [prefixEnd,prefixInstructions,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,MachineState.getMem,raw,pc,signExtend12,signExtend13] <;>
    intro reg h5 h11 <;> cases reg <;> simp_all

def digitsInstructions : List Instr :=
  [.SD .x10 .x5 0,.SLLI .x6 .x11 32,.SRLI .x6 .x6 32,.SD .x10 .x6 16,
   .SRLI .x7 .x11 32,.SD .x10 .x7 24,.ADDI .x5 .x0 2]
def digitsEnd (state : State) : State := digitsInstructions.foldl execInstrBr state

private theorem ordinary_sd (state : State) (base value : Reg) (offset : BitVec 12)
    (access : accessValid (state.getReg base+signExtend12 offset) 8=true) :
    ordinaryStep state (.base (.SD base value offset))=some (execInstrBr state (.SD base value offset)) := by
  change (if accessValid (state.getReg base+signExtend12 offset) 8 then some _ else none)=_
  rw [access];rfl

theorem run_digits (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*538))
    (slot : SlotSafe (state.getReg .x10)) : Runs Program.image state (digitsEnd state) 7 7 := by
  apply run_path digitsInstructions [538,539,540,541,542,543,544] state rfl
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> simp [digitsInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i;fin_cases i <;> decide
  · intro i;fin_cases i <;> try rfl
    · exact ordinary_sd _ .x10 .x5 0 (by simpa [wordAddress,signExtend12] using slotWord_access slot 0 (by decide))
    · apply ordinary_sd _ .x10 .x6 16
      simp only [digitsInstructions,List.take,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,reg_setReg,reg_setMem,reduceCtorEq,↓reduceIte,BitVec.add_zero]
      change accessValid (state.getReg .x10+16#64) 8=true
      exact slotWord_access slot 2 (by decide)
    · apply ordinary_sd _ .x10 .x7 24
      simp only [digitsInstructions,List.take,List.foldl_cons,List.foldl_nil,execInstrBr,
        MachineState.getReg_setPC,reg_setReg,reg_setMem,reduceCtorEq,↓reduceIte,BitVec.add_zero]
      change accessValid (state.getReg .x10+24#64) 8=true
      exact slotWord_access slot 3 (by decide)
  · intro i;fin_cases i <;> rfl

theorem digitsEnd_fields (state : State) :
    (digitsEnd state).getReg .x5=2#64 ∧
    (digitsEnd state).getReg .x6=(state.getReg .x11 <<< 32) >>> 32 ∧
    (digitsEnd state).getReg .x7=state.getReg .x11 >>> 32 ∧
    (digitsEnd state).pc=state.pc+28#64 ∧
    (∀ address,(digitsEnd state).getMem address=
      if address=state.getReg .x10+24#64 then state.getReg .x11 >>> 32
      else if address=state.getReg .x10+16#64 then (state.getReg .x11 <<< 32) >>> 32
      else if address=state.getReg .x10 then state.getReg .x5 else state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x5 → reg≠.x6 → reg≠.x7 → (digitsEnd state).getReg reg=state.getReg reg) := by
  simp only [digitsEnd,digitsInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg_setPC,MachineState.getMem_setPC,MachineState.getMem_setReg,
    reg_setReg,reg_setMem,mem_setMem,reduceCtorEq,↓reduceIte,signExtend12,BitVec.add_zero,
    reg_zero,pc_setPC,MachineState.pc_setReg,MachineState.pc_setMem,BitVec.add_assoc]
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · intro address
    change (if address=state.getReg .x10+24#64 then state.getReg .x11 >>> 32
      else if address=state.getReg .x10+16#64 then (state.getReg .x11 <<< 32) >>> 32
      else if address=state.getReg .x10+0#64 then state.getReg .x5 else state.getMem address)=_
    simp only [BitVec.add_zero]
  · intro reg h5 h6 h7;simp [h5,h6,h7]

inductive Width | zero | one | two
  deriving DecidableEq

def widthValue (width : Width) : Nat := match width with | .zero => 0 | .one => 1 | .two => 2

def WidthCondition (state : State) (width : Width) : Prop :=
  match width with
  | .zero => state.getReg .x7=0#64 ∧ state.getReg .x6=0#64
  | .one => state.getReg .x7=0#64 ∧ state.getReg .x6≠0#64
  | .two => state.getReg .x7≠0#64

def tailInstructions (width : Width) : List Instr :=
  [.BNE .x7 .x0 20] ++ (if width=.two then [] else [.ADDI .x5 .x0 1,.BNE .x6 .x0 12]) ++
    (if width=.zero then [.ADDI .x5 .x0 0,.SD .x10 .x0 0] else []) ++
    [.SD .x10 .x5 8,.JALR .x0 .x1 0]
def tailPositions (width : Width) : List Nat :=
  [545] ++ (if width=.two then [] else [546,547]) ++ (if width=.zero then [548,549] else []) ++ [550,551]
def tailEnd (state : State) (width : Width) : State := (tailInstructions width).foldl execInstrBr state

private theorem addi_register (state : State) (dst src reg : Reg) (immediate : BitVec 12)
    (different : reg≠dst) :
    (execInstrBr state (.ADDI dst src immediate)).getReg reg=state.getReg reg := by
  simp only [execInstrBr,MachineState.getReg_setPC,reg_setReg,if_neg different,ite_self]

private theorem addi_five_address (state : State) (src : Reg) (immediate : BitVec 12) :
    (execInstrBr state (.ADDI .x5 src immediate)).getReg .x10=state.getReg .x10 :=
  addi_register _ _ _ _ _ (by decide)

private theorem sd_register (state : State) (base src reg : Reg) (immediate : BitVec 12) :
    (execInstrBr state (.SD base src immediate)).getReg reg=state.getReg reg := by
  simp only [execInstrBr,MachineState.getReg_setPC,reg_setMem]

theorem run_tail (state : State) (width : Width)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*545))
    (condition : WidthCondition state width) (slot : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (tailEnd state width)
      (tailInstructions width).length (tailInstructions width).length := by
  have signAccess : accessValid (state.getReg .x10) 8=true := by simpa [wordAddress] using slotWord_access slot 0 (by decide)
  have lengthAccess : accessValid (state.getReg .x10+8#64) 8=true := slotWord_access slot 1 (by decide)
  apply run_path (tailInstructions width) (tailPositions width) state (by cases width <;> rfl)
  · intro i;cases width <;> fin_cases i <;> rfl
  · intro i;cases width <;> fin_cases i <;> (try rcases condition with ⟨h7,h6⟩)
    all_goals try (change state.regs .x7=0#64 at h7)
    all_goals try (change state.regs .x6=0#64 at h6)
    all_goals try (change state.regs .x6≠0#64 at h6)
    all_goals try (change state.regs .x7≠0#64 at condition)
    all_goals simp_all [tailInstructions,tailPositions,execInstrBr,MachineState.getReg,
      MachineState.setPC,MachineState.setReg,signExtend12,signExtend13]
  · intro i;cases width <;> fin_cases i <;> simp [tailPositions]
  · intro i;cases width <;> fin_cases i <;> try rfl
    all_goals first | apply ordinary_sd _ .x10 .x0 0 | apply ordinary_sd _ .x10 .x5 8
    all_goals simp only [tailInstructions,List.take,List.foldl_cons,List.foldl_nil,List.append_nil,
      List.cons_append,List.nil_append,reduceCtorEq,↓reduceIte,bne_register,addi_five_address,sd_register]
    all_goals first | exact lengthAccess | simpa only [show signExtend12 (0 : BitVec 12)=0#64 from rfl,BitVec.add_zero] using signAccess
  · intro i;cases width <;> fin_cases i <;> rfl

theorem tailEnd_fields (state : State) (width : Width)
    (condition : WidthCondition state width) (two : state.getReg .x5=2#64) :
    (tailEnd state width).pc=state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ address,(tailEnd state width).getMem address=
      if address=state.getReg .x10+8#64 then BitVec.ofNat 64 (widthValue width)
      else if width=.zero ∧ address=state.getReg .x10 then 0#64 else state.getMem address) ∧
    (∀ (reg : Reg),reg≠.x5 → (tailEnd state width).getReg reg=state.getReg reg) := by
  cases width <;>
    simp_all [tailEnd,tailInstructions,WidthCondition,widthValue,execInstrBr,MachineState.getReg,
      MachineState.setPC,MachineState.setReg,MachineState.setMem,MachineState.getMem,signExtend12] <;>
    intro reg h5 <;> cases reg <;> simp_all

def wordNegative (word : BitVec 64) : Bool := word.slt (0#64)
def wordMagnitude (word : BitVec 64) : BitVec 64 := if wordNegative word then -word else word

theorem wordNegative_eq_msb (word : BitVec 64) : wordNegative word=word.msb := by
  simp [wordNegative,BitVec.slt_eq_decide,BitVec.msb_eq_toInt]

theorem signed_wordMagnitude (word : BitVec 64) :
    (if wordNegative word then -((wordMagnitude word).toNat : Int) else ((wordMagnitude word).toNat : Int))=word.toInt := by
  rw [wordNegative_eq_msb]
  cases h : word.msb with
  | false => simp [wordMagnitude,wordNegative_eq_msb,h,BitVec.toInt_eq_toNat_of_msb h]
  | true =>
    have positive : 0<word.toNat := by
      have h:=BitVec.msb_eq_true_iff_two_mul_ge.mp h
      omega
    simp only [wordMagnitude,wordNegative_eq_msb,h,↓reduceIte]
    rw [BitVec.toNat_neg_of_pos (by exact positive),BitVec.toInt_eq_msb_cond,h]
    have bound:=word.isLt
    norm_num
    omega

def wordDigits (word : BitVec 64) : List Nat :=
  if word.toNat/limbBase=0 then if word.toNat%limbBase=0 then [] else [word.toNat%limbBase]
  else [word.toNat%limbBase,word.toNat/limbBase]

theorem wordDigits_valid (word : BitVec 64) : ValidLimbs (wordDigits word) := by
  have low : word.toNat%limbBase<limbBase := Nat.mod_lt _ (by decide)
  have high : word.toNat/limbBase<limbBase := by
    apply (Nat.div_lt_iff_lt_mul (show 0<limbBase by decide)).2
    have h:=word.isLt
    change word.toNat<2^64
    exact h
  unfold wordDigits
  split_ifs <;> simp_all [ValidLimbs]

theorem wordDigits_canonical (word : BitVec 64) :
    wordDigits word≠[] → (wordDigits word).getLast!≠0 := by
  unfold wordDigits
  split_ifs <;> simp_all

theorem wordDigits_value (word : BitVec 64) : limbValue (wordDigits word)=word.toNat := by
  have decomposition:=Nat.mod_add_div word.toNat limbBase
  unfold wordDigits
  split_ifs <;> simp_all [limbValue]

theorem wordDigits_length (word : BitVec 64) : (wordDigits word).length≤2 := by
  unfold wordDigits
  split_ifs <;> simp

theorem wordDigits_zero (word : BitVec 64) : wordDigits word=[] ↔ word=0#64 := by
  constructor
  · intro h
    have value:=wordDigits_value word
    rw [h] at value
    apply BitVec.eq_of_toNat_eq
    simpa [limbValue] using value.symm
  · rintro rfl;decide


def widthFor (word : BitVec 64) : Width :=
  if word.toNat/limbBase=0 then if word.toNat%limbBase=0 then .zero else .one else .two

theorem word_zero_iff (word : BitVec 64) : word=0#64 ↔ word.toNat=0 := by
  constructor
  · rintro rfl;rfl
  · intro h;apply BitVec.eq_of_toNat_eq;exact h

theorem widthFor_condition (state : State) (word : BitVec 64)
    (low : state.getReg .x6=(word <<< 32) >>> 32)
    (high : state.getReg .x7=word >>> 32) : WidthCondition state (widthFor word) := by
  have lowZero : state.getReg .x6=0#64 ↔ word.toNat%limbBase=0 := by
    rw [low,word_zero_iff,lowLimb32_toNat]
  have highZero : state.getReg .x7=0#64 ↔ word.toNat/limbBase=0 := by
    rw [high,word_zero_iff,highLimb32_toNat]
  unfold widthFor
  split_ifs <;> simp_all [WidthCondition]

theorem widthFor_length (word : BitVec 64) : widthValue (widthFor word)=(wordDigits word).length := by
  unfold widthFor wordDigits
  split_ifs <;> rfl

def wordEnd (state : State) : State :=
  tailEnd (digitsEnd (prefixEnd state (wordNegative (state.getReg .x11))))
    (widthFor (wordMagnitude (state.getReg .x11)))

/-- Full concrete conversion call, for every signed 64-bit input word. -/
theorem run_word (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*534))
    (slot : SlotSafe (state.getReg .x10)) :
    ∃ steps,Runs Program.image state (wordEnd state) steps steps ∧ steps≤18 := by
  let negative:=wordNegative (state.getReg .x11)
  let prepared:=prefixEnd state negative
  let written:=digitsEnd prepared
  let magnitude:=wordMagnitude (state.getReg .x11)
  let width:=widthFor magnitude
  have pf:=prefixEnd_fields state negative pc rfl
  have sign : prepared.getReg .x11=magnitude := pf.2.2.1
  have destination : prepared.getReg .x10=state.getReg .x10 := pf.2.2.2.2 .x10 (by decide) (by decide)
  have preparedSafe : SlotSafe (prepared.getReg .x10) := by rw [destination];exact slot
  have df:=digitsEnd_fields prepared
  have writtenPc : written.pc=BitVec.ofNat 64 (4096+4*545) := by rw [df.2.2.2.1,pf.1];rfl
  have writtenSafe : SlotSafe (written.getReg .x10) := by
    rw [df.2.2.2.2.2 .x10 (by decide) (by decide) (by decide),destination];exact slot
  have condition : WidthCondition written width := widthFor_condition written magnitude
    (by rw [df.2.1,sign]) (by rw [df.2.2.1,sign])
  refine ⟨(prefixInstructions negative).length+7+(tailInstructions width).length,
    (run_prefix state negative pc rfl).thenDo (run_digits prepared pf.1 preparedSafe) |>.thenDo
      (run_tail written width writtenPc condition writtenSafe),?_⟩
  cases negative <;> cases width <;> simp [prefixInstructions,tailInstructions]

theorem wordEnd_fields (state : State) (pc : state.pc=BitVec.ofNat 64 (4096+4*534)) :
    (wordEnd state).pc=state.getReg .x1 &&& ~~~(1#64) ∧
    (∀ (reg : Reg),reg≠.x5 → reg≠.x6 → reg≠.x7 → reg≠.x11 →
      (wordEnd state).getReg reg=state.getReg reg) ∧
    (∀ address,(wordEnd state).getMem address=
      if address=state.getReg .x10+8#64 then BitVec.ofNat 64 (wordDigits (wordMagnitude (state.getReg .x11))).length
      else if widthFor (wordMagnitude (state.getReg .x11))=.zero ∧ address=state.getReg .x10 then 0#64
      else if address=state.getReg .x10+24#64 then wordMagnitude (state.getReg .x11) >>> 32
      else if address=state.getReg .x10+16#64 then (wordMagnitude (state.getReg .x11) <<< 32) >>> 32
      else if address=state.getReg .x10 then (if wordNegative (state.getReg .x11) then 1#64 else 0#64)
      else state.getMem address) := by
  let negative:=wordNegative (state.getReg .x11)
  let prepared:=prefixEnd state negative
  let written:=digitsEnd prepared
  let magnitude:=wordMagnitude (state.getReg .x11)
  let width:=widthFor magnitude
  have pf:=prefixEnd_fields state negative pc rfl
  have sign : prepared.getReg .x11=magnitude := pf.2.2.1
  have df:=digitsEnd_fields prepared
  have condition : WidthCondition written width := widthFor_condition written magnitude
    (by rw [df.2.1,sign]) (by rw [df.2.2.1,sign])
  have tf:=tailEnd_fields written width condition df.1
  have regs (reg : Reg) (h5 : reg≠.x5) (h6 : reg≠.x6) (h7 : reg≠.x7) (h11 : reg≠.x11) :
      written.getReg reg=state.getReg reg :=
    (df.2.2.2.2.2 reg h5 h6 h7).trans (pf.2.2.2.2 reg h5 h11)
  refine ⟨?_,?_,?_⟩
  · change (tailEnd written width).pc=_
    rw [tf.1,regs .x1 (by decide) (by decide) (by decide) (by decide)]
  · intro reg h5 h6 h7 h11
    exact (tf.2.2 reg h5).trans (regs reg h5 h6 h7 h11)
  · intro address
    change (tailEnd written width).getMem address=_
    rw [tf.2.1,regs .x10 (by decide) (by decide) (by decide) (by decide),widthFor_length]
    rw [df.2.2.2.2.1,pf.2.2.2.2 .x10 (by decide) (by decide),pf.2.1,sign,pf.2.2.2.1]

end HermiteSVP.RiscvCandidate.ProgramSetWord
