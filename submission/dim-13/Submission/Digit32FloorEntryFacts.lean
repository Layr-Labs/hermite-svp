import Submission.Digit32FloorEntryBlocks

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbArithmetic

def control (s : State) (offset : Nat) : Word := s.getReg .x17+BitVec.ofNat 64 offset
def inputN (s : State) : Word := s.getMem (s.getReg .x18-16)
def inputM (s : State) : Word := s.getMem (s.getReg .x19-16)
def inputSign (s : State) : Word := bitWord (s.getMem (s.getReg .x18-8) != 0)
def uPointer (s : State) : Word := control s 128
def vPointer (s : State) : Word := control s 212808
def qPointer (s : State) : Word := control s 425480

theorem nonzero_bit (w : Word) : (if (0#64).ult w then (1#64) else 0#64)=bitWord (w != 0#64) := by
  by_cases zero : w=0#64
  · subst w;rfl
  · have positive : 0<w.toNat := by
      by_contra no
      have eq : w.toNat=0 := by omega
      exact zero (BitVec.eq_of_toNat_eq eq)
    simp [BitVec.ult_eq_decide,positive,bitWord,zero]

private theorem block_register (block : List Instr) (s : State) (r : Reg) (nonzero : r≠.x0)
    (valid : ∀ i∈block,sequentialInstruction i=true)
    (apart : ∀ i∈block,FixedMemorySafety.writtenReg i≠r) :
    (runBlock block s).getReg r=s.getReg r := by
  induction block generalizing s with
  | nil => rfl
  | cons i rest ih =>
    exact (ih (execInstrBr s i) (fun j member => valid j (by simp [member]))
      (fun j member => apart j (by simp [member]))).trans
      (FixedMemorySafety.written_preserves i (valid i (by simp)) r (apart i (by simp)) nonzero s)

theorem header_register (s : State) (r : Reg) (apart : r∉[.x22,.x23,.x28]) :
    (headerState s).getReg r=s.getReg r := by
  by_cases zero : r=.x0
  · subst r;rfl
  · apply block_register headerBlock s r zero
    · intro i member
      simp only [headerBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro i member
      simp only [headerBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [FixedMemorySafety.writtenReg,ne_comm]


theorem compareSetup_register (s : State) (r : Reg) (apart : r∉[.x4,.x5,.x6,.x7]) :
    (compareSetupState s).getReg r=s.getReg r := by
  by_cases zero : r=.x0
  · subst r;rfl
  · apply block_register compareSetupBlock s r zero
    · intro i member
      simp only [compareSetupBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro i member
      simp only [compareSetupBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [FixedMemorySafety.writtenReg,ne_comm]


theorem small_register (s : State) (r : Reg) (apart : r∉[.x2,.x4,.x5]) :
    (smallState s).getReg r=s.getReg r := by
  by_cases zero : r=.x0
  · subst r;rfl
  · apply block_register smallBlock s r zero
    · intro i member
      simp only [smallBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro i member
      simp only [smallBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl <;> simp_all [FixedMemorySafety.writtenReg,ne_comm]


theorem direct_register (s : State) (r : Reg) (apart : r∉[.x19,.x31]) :
    (directState s).getReg r=s.getReg r := by
  by_cases zero : r=.x0
  · subst r;rfl
  · apply block_register directBlock s r zero
    · intro i member
      simp only [directBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl <;> rfl
    · intro i member
      simp only [directBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl <;> simp_all [FixedMemorySafety.writtenReg,ne_comm]


theorem normalize_register (s : State) (r : Reg) (apart : r∉[.x3,.x4,.x5,.x10,.x24,.x25,.x26]) :
    (normalizeState s).getReg r=s.getReg r := by
  by_cases zero : r=.x0
  · subst r;rfl
  · apply block_register normalizeBlock s r zero
    · intro i member
      simp only [normalizeBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · intro i member
      simp only [normalizeBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [FixedMemorySafety.writtenReg,ne_comm]


theorem ready_register (s : State) (r : Reg) (apart : r∉[.x11,.x20,.x21]) :
    (readyState s).getReg r=s.getReg r := by
  by_cases zero : r=.x0
  · subst r;rfl
  · apply block_register readyBlock s r zero
    · intro i member
      simp only [readyBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl <;> rfl
    · intro i member
      simp only [readyBlock,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl <;> simp_all [FixedMemorySafety.writtenReg,ne_comm]


theorem header_values (s : State) : (headerState s).getReg .x22=inputN s ∧
    (headerState s).getReg .x23=inputM s ∧ (headerState s).getReg .x28=inputSign s := by
  have n : (headerState s).getReg .x22=s.getMem (s.getReg .x18+signExtend12 (-16)) := rfl
  have m : (headerState s).getReg .x23=s.getMem (s.getReg .x19+signExtend12 (-16)) := rfl
  have sign : (headerState s).getReg .x28=
      if (0#64).ult (s.getMem (s.getReg .x18+signExtend12 (-8))) then 1#64 else 0#64 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [n,inputN,BitVec.sub_eq_add_neg];rfl
  · rw [m,inputM,BitVec.sub_eq_add_neg];rfl
  · rw [sign,nonzero_bit,inputSign,BitVec.sub_eq_add_neg];rfl

def headerStore (s : State) : State :=
  (((((s.setMem (control s 0) (s.getReg .x18)).setMem (control s 8) (s.getReg .x19)).setMem
    (control s 16) (s.getReg .x20)).setMem (control s 24) (inputN s)).setMem
    (control s 32) (inputM s)).setMem (control s 40) (inputSign s)

theorem header_memory (s : State) : (headerState s).mem=(headerStore s).mem := by
  simp [headerState,headerBlock,headerStore,control,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setMem,MachineState.getMem,MachineState.setPC,inputN,inputM,inputSign,
    BitVec.sub_eq_add_neg,signExtend12,nonzero_bit]

theorem header_frame (s : State) (address : Word)
    (apart : ∀ off∈[0,8,16,24,32,40],address≠control s off) :
    (headerState s).getMem address=s.getMem address := by
  change (headerState s).mem address=_
  rw [header_memory]
  change (headerStore s).getMem address=_
  simp only [headerStore,MachineState.getMem_setMem_ne (apart 40 (by simp)),
    MachineState.getMem_setMem_ne (apart 32 (by simp)),
    MachineState.getMem_setMem_ne (apart 24 (by simp)),
    MachineState.getMem_setMem_ne (apart 16 (by simp)),
    MachineState.getMem_setMem_ne (apart 8 (by simp)),
    MachineState.getMem_setMem_ne (apart 0 (by simp))]

theorem compareSetup_memory (s : State) : (compareSetupState s).mem=s.mem := rfl

theorem compareSetup_values (s : State) :
    (compareSetupState s).getReg .x5=(s.getReg .x18+(s.getReg .x22 <<< 3))-8 ∧
    (compareSetupState s).getReg .x6=(s.getReg .x19+(s.getReg .x22 <<< 3))-8 ∧
    (compareSetupState s).getReg .x7=s.getReg .x22 := by
  simp [compareSetupState,compareSetupBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC,signExtend12]
  constructor <;> bv_omega

def smallAddress (s : State) : Word := (s.getReg .x18+(s.getReg .x22 <<< 3))-8

theorem small_memory (s : State) : (smallState s).mem=s.mem := rfl

theorem small_value (s : State) : (smallState s).getReg .x2=
    bitWord (s.getMem (smallAddress s) != 0) &&& s.getReg .x28 := by
  have effect : (smallState s).getReg .x2=
      (if (0#64).ult (s.getMem ((s.getReg .x18+(s.getReg .x22 <<< 3))+signExtend12 (-8)))
        then 1#64 else 0#64) &&& s.getReg .x28 := rfl
  rw [effect,nonzero_bit,smallAddress,BitVec.sub_eq_add_neg]
  rfl

theorem direct_memory (s : State) : (directState s).mem=(s.setMem (s.getReg .x20) (s.getReg .x2)).mem := by
  simp [directState,directBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,signExtend12]

theorem direct_values (s : State) : (directState s).getReg .x31=1 ∧
    (directState s).getReg .x19=s.getReg .x20 ∧ (directState s).getReg .x20=s.getReg .x20 := by
  simp [directState,directBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,signExtend12]

theorem directJump_memory (s : State) : (directJump s).mem=(s.setMem (s.getReg .x20) (s.getReg .x2)).mem :=
  (jump_memory (directState s) _).trans (direct_memory s)

theorem directJump_register (s : State) (r : Reg) (apart : r∉[.x19,.x31]) :
    (directJump s).getReg r=s.getReg r :=
  (jump_register (directState s) _ r).trans (direct_register s r apart)

theorem directJump_values (s : State) : (directJump s).getReg .x31=1 ∧
    (directJump s).getReg .x19=s.getReg .x20 ∧ (directJump s).getReg .x20=s.getReg .x20 := by
  rw [directJump,jump_register,jump_register,jump_register]
  exact direct_values s

private theorem v_offset (w : Word) :
    (((0#64+signExtend12 52) <<< 12)+w)+signExtend12 (-184)=w+212808#64 := by
  change (((0#64+52#64) <<< 12)+w)+18446744073709551432#64=w+212808#64
  bv_omega

private theorem q_offset (w : Word) :
    (((0#64+signExtend12 104) <<< 12)+w)+signExtend12 (-504)=w+425480#64 := by
  change (((0#64+104#64) <<< 12)+w)+18446744073709551112#64=w+425480#64
  bv_omega

theorem normalize_pointers (s : State) : (normalizeState s).getReg .x24=uPointer s ∧
    (normalizeState s).getReg .x25=vPointer s ∧ (normalizeState s).getReg .x26=qPointer s := by
  have a : (normalizeState s).getReg .x24=s.getReg .x17+128 := rfl
  have b : (normalizeState s).getReg .x25=(((0#64+signExtend12 52) <<< 12)+s.getReg .x17)+signExtend12 (-184) := rfl
  have c : (normalizeState s).getReg .x26=(((0#64+signExtend12 104) <<< 12)+s.getReg .x17)+signExtend12 (-504) := rfl
  exact ⟨a,b.trans (v_offset _),c.trans (q_offset _)⟩

def divisorTopAddress (s : State) : Word := (s.getReg .x19+(s.getReg .x23 <<< 3))-8

private theorem block_append (left right : List Instr) (s : State) :
    runBlock (left++right) s=runBlock right (runBlock left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (execInstrBr s i)

private theorem load_tail_value (s : State) :
    let t := runBlock [.LD .x3 .x5 (-8),.ADDI .x4 .x0 1,.SLLI .x4 .x4 31,.ADDI .x10 .x0 0] s
    t.getReg .x3=t.getMem (s.getReg .x5+signExtend12 (-8)) := by
  rfl

theorem normalize_top (s : State) : (normalizeState s).getReg .x3=
    (normalizeState s).getMem (divisorTopAddress s) := by
  let before := runBlock (normalizeBlock.take 14) s
  have split : normalizeState s=
      runBlock [.LD .x3 .x5 (-8),.ADDI .x4 .x0 1,.SLLI .x4 .x4 31,.ADDI .x10 .x0 0] before := by
    rw [normalizeState,show normalizeBlock=normalizeBlock.take 14++
      [.LD .x3 .x5 (-8),.ADDI .x4 .x0 1,.SLLI .x4 .x4 31,.ADDI .x10 .x0 0] from rfl,block_append]
  have pointer : before.getReg .x5=s.getReg .x19+(s.getReg .x23 <<< 3) := rfl
  rw [split,load_tail_value,pointer,divisorTopAddress,BitVec.sub_eq_add_neg]
  rfl

theorem normalize_scan (s : State) : (normalizeState s).getReg .x4=2147483648#64 ∧
    (normalizeState s).getReg .x10=0 := by
  have threshold : (normalizeState s).getReg .x4=(0#64+signExtend12 1) <<< 31 := rfl
  refine ⟨threshold.trans ?_,rfl⟩
  change (0#64+1#64) <<< 31=2147483648#64
  bv_omega

def normalizeStore (s : State) : State :=
  ((s.setMem (control s 64) (uPointer s)).setMem (control s 72) (vPointer s)).setMem (control s 80) (qPointer s)

theorem normalize_memory (s : State) : (normalizeState s).mem=(normalizeStore s).mem := by
  have effect : (normalizeState s).mem=
      (((s.setMem (control s 64) (uPointer s)).setMem (control s 72)
        ((((0#64+signExtend12 52) <<< 12)+s.getReg .x17)+signExtend12 (-184))).setMem (control s 80)
        ((((0#64+signExtend12 104) <<< 12)+s.getReg .x17)+signExtend12 (-504))).mem := rfl
  rw [v_offset,q_offset] at effect
  exact effect

theorem ready_memory (s : State) : (readyState s).mem=(s.setMem (control s 48) (s.getReg .x10)).mem := by
  simp [readyState,readyBlock,control,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

theorem ready_values (s : State) : (readyState s).getReg .x11=0 ∧
    (readyState s).getReg .x20=s.getReg .x24 ∧ (readyState s).getReg .x21=s.getReg .x22 := by
  simp [readyState,readyBlock,runBlock,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

end HermiteSVP.Lll.Digit32FloorEntry
