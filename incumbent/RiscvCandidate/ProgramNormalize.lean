import RiscvCandidate.ProgramMemory
import RiscvCandidate.ProgramLayout
import RiscvCandidate.ShiftCanonical
import Std.Tactic.BVDecide
import RiscvCandidate.ProgramFast

/-! Concrete normalization of signed integer slots, including removal of high
zero limbs. No arithmetic oracle is added: each block checks Program.image. -/

namespace HermiteSVP.RiscvCandidate.ProgramNormalize
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/-- A bounded, possibly noncanonical integer representation. -/
def RawStores (state : State) (address : BitVec 64)
    (negative : Bool) (digits : List Nat) : Prop :=
  state.getMem address = (if negative then 1 else 0) ∧
  state.getMem (address + 8) = BitVec.ofNat 64 digits.length ∧
  digits.length ≤ Program.limbCapacity ∧ ValidLimbs digits ∧
  ∀ i : Fin digits.length,
    state.getMem (limbAddress address i.val) = BitVec.ofNat 64 digits[i.val]

def DigitsAt (state : State) (address : BitVec 64) (digits : List Nat) : Prop :=
  ∀ i : Fin digits.length,
    state.getMem (limbAddress address i.val) = BitVec.ofNat 64 digits[i.val]

def RegistersPreserved (start finish : State) : Prop :=
  ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → finish.getReg reg = start.getReg reg

def MemoryPreserved (start finish : State) (address : BitVec 64) : Prop :=
  ∀ location, location ≠ address → location ≠ address + 8#64 →
    finish.getMem location = start.getMem location

private theorem natWord_zero {n : Nat} (bound : n ≤ 256) :
    (BitVec.ofNat 64 n = 0) ↔ n = 0 := by
  constructor
  · intro h
    have h := congrArg BitVec.toNat h
    change n % 2^64 = 0 at h
    rwa [Nat.mod_eq_of_lt (by omega)] at h
  · rintro rfl; rfl

/-- Check one finite instruction path, including its possibly nonsequential PCs. -/
theorem run_path (instructions : List Instr) (positions : List Nat) (state : State)
    (same : positions.length = instructions.length)
    (decoded : ∀ i : Fin instructions.length,
      (fastCode (positions[i.val]'(by omega))).bind decodeInstruction =
        some (.base instructions[i.val]))
    (pcs : ∀ i : Fin instructions.length,
      ((instructions.take i.val).foldl execInstrBr state).pc =
        BitVec.ofNat 64 (4096 + 4 * positions[i.val]'(by omega)))
    (small : ∀ i : Fin instructions.length, positions[i.val]'(by omega) < 2^40)
    (safe : ∀ i : Fin instructions.length,
      ordinaryStep ((instructions.take i.val).foldl execInstrBr state)
        (.base instructions[i.val]) =
      some (execInstrBr ((instructions.take i.val).foldl execInstrBr state) instructions[i.val]))
    (prices : ∀ i : Fin instructions.length, instructionCycles (.base instructions[i.val]) = 1) :
    Runs Program.image state (instructions.foldl execInstrBr state)
      instructions.length instructions.length := by
  have next (i : Fin instructions.length) :
      (instructions.take (i.val+1)).foldl execInstrBr state =
        execInstrBr ((instructions.take i.val).foldl execInstrBr state) instructions[i.val] := by
    rw [List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
    rfl
  have result := Runs.trace (fun i => (instructions.take i).foldl execInstrBr state)
    instructions.length 1 (by
      intro i hi
      let j : Fin instructions.length := ⟨i,hi⟩
      refine ⟨.base instructions[i], ?_, ?_, prices j⟩
      · exact fetch_fast _ _ _ _ (small j) (pcs j) (decoded j)
      · rw [next j]; exact safe j)
  simpa using result

def digitInstructions : List Instr :=
  [.BEQ .x5 .x0 32, .ADDI .x6 .x5 (-1), .SLLI .x6 .x6 3,
   .ADD .x6 .x6 .x10, .LD .x7 .x6 16, .BNE .x7 .x0 16]
def digitEnd (state : State) : State := digitInstructions.foldl execInstrBr state

theorem run_digit (state : State) (count : Nat) (bound : count + 1 ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 555))
    (counter : state.getReg .x5 = BitVec.ofNat 64 (count+1))
    (slot : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (digitEnd state) 6 6 := by
  have nonzero : state.getReg .x5 ≠ 0 := by
    intro h
    rw [counter] at h
    have number := congrArg BitVec.toNat h
    change (count+1) % 2^64 = 0 at number
    rw [Nat.mod_eq_of_lt (by omega)] at number
    omega
  have rawNonzero : state.regs .x5 ≠ 0#64 := nonzero
  have rawCounter : state.regs .x5 = BitVec.ofNat 64 (count+1) := counter
  have predecessor : BitVec.ofNat 64 (count+1) + signExtend12 (-1) = BitVec.ofNat 64 count := by
    rw [BitVec.ofNat_add]
    change (BitVec.ofNat 64 count + 1) + (-1) = _
    simp [BitVec.add_assoc]
  have shifted : (BitVec.ofNat 64 count <<< 3) = BitVec.ofNat 64 (8*count) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
    change BitVec.ofNat 64 count * 8 = 8 * BitVec.ofNat 64 count
    exact BitVec.mul_comm _ _
  have access := slotLimb_access slot count (by change count < 256; omega)
  apply run_path digitInstructions [555,556,557,558,559,560] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [digitInstructions,execInstrBr,MachineState.getReg,rawNonzero,pc,MachineState.setPC] <;>
      try simp only [BitVec.add_assoc] <;> rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    have address :
        ((digitInstructions.take 4).foldl execInstrBr state).getReg .x6 + signExtend12 16 =
          wordAddress (state.getReg .x10) (16 + 8*count) := by
      simp only [digitInstructions, List.take, List.foldl_cons, List.foldl_nil]
      simp only [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
        beq_iff_eq,rawNonzero,↓reduceIte]
      simp only [reduceCtorEq, ↓reduceIte]
      change ((state.regs .x5 + signExtend12 (-1)) <<< 3 + state.regs .x10) +
        signExtend12 16 = _
      rw [rawCounter,predecessor,shifted]
      simp only [wordAddress,BitVec.ofNat_add]
      change (BitVec.ofNat 64 (8*count) + state.regs .x10) + 16 =
        state.regs .x10 + (16 + BitVec.ofNat 64 (8*count))
      ac_rfl
    change (if accessValid
      (((digitInstructions.take 4).foldl execInstrBr state).getReg .x6 + signExtend12 16) 8
      then some _ else none) = _
    rw [address,access]
    rfl
  · intro i; fin_cases i <;> rfl

theorem digitEnd_memory (state : State) (address : BitVec 64) :
    (digitEnd state).getMem address = state.getMem address := by
  simp only [digitEnd,digitInstructions,List.foldl_cons,List.foldl_nil,bne_memory]
  simp only [execInstrBr,MachineState.getMem_setPC,MachineState.getMem_setReg]
  exact beq_memory _ _ _ _ _

theorem digitEnd_register_frame (state : State) (reg : Reg)
    (h6 : reg ≠ .x6) (h7 : reg ≠ .x7) :
    (digitEnd state).getReg reg = state.getReg reg := by
  simp only [digitEnd,digitInstructions,List.foldl_cons,List.foldl_nil,bne_register]
  by_cases h : state.regs .x5 = 0#64 <;>
    simp [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,h,h6,h7]

theorem digitEnd_top_word (state : State) :
    (digitEnd state).getReg .x7 =
      state.getMem (((state.getReg .x5 + (-1)) <<< 3) + state.getReg .x10 + 16) := by
  simp only [digitEnd,digitInstructions,List.foldl_cons,List.foldl_nil,bne_register]
  by_cases h : state.regs .x5 = 0#64 <;>
    simp [execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,
      MachineState.getMem,h,signExtend12] <;> rfl

theorem digitEnd_top (state : State) (count : Nat)
    (counter : state.getReg .x5 = BitVec.ofNat 64 (count+1)) :
    (digitEnd state).getReg .x7 = state.getMem (limbAddress (state.getReg .x10) count) := by
  rw [digitEnd_top_word,counter,BitVec.ofNat_add]
  have add : (BitVec.ofNat 64 count + 1#64 + (-1#64)) = BitVec.ofNat 64 count := by
    simp [BitVec.add_assoc]
  change state.getMem (((BitVec.ofNat 64 count + 1#64 + (-1#64)) <<< (3:Nat)) +
    state.getReg .x10 + 16#64) = _
  rw [add,BitVec.shiftLeft_eq_mul_twoPow]
  unfold limbAddress
  apply congrArg (state.getMem)
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  change BitVec.ofNat 64 count * 8 + state.getReg .x10 + 16 =
    state.getReg .x10 + (16 + 8 * BitVec.ofNat 64 count)
  rw [BitVec.mul_comm]
  ac_rfl

def dropInstructions : List Instr := [.ADDI .x5 .x5 (-1), .JAL .x0 (-28)]
def dropEnd (state : State) : State := dropInstructions.foldl execInstrBr state

theorem run_drop (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*561)) :
    Runs Program.image state (dropEnd state) 2 2 := by
  apply run_path dropInstructions [561,562] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [dropInstructions,execInstrBr,pc,MachineState.setPC]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem dropEnd_counter (state : State) (count : Nat)
    (counter : state.getReg .x5 = BitVec.ofNat 64 (count+1)) :
    (dropEnd state).getReg .x5 = BitVec.ofNat 64 count := by
  simp only [dropEnd,dropInstructions,List.foldl_cons,List.foldl_nil,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC,reduceCtorEq,↓reduceIte]
  change state.getReg .x5 + signExtend12 (-1) = _
  rw [counter]
  rw [BitVec.ofNat_add]
  change BitVec.ofNat 64 count + 1 + (-1) = _
  simp [BitVec.add_assoc]

theorem dropEnd_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*561)) :
    (dropEnd state).pc = BitVec.ofNat 64 (4096+4*555) := by
  simp [dropEnd,dropInstructions,execInstrBr,MachineState.setPC,pc,signExtend21]

theorem dropEnd_register_frame (state : State) (reg : Reg) (h5 : reg ≠ .x5) :
    (dropEnd state).getReg reg = state.getReg reg := by
  simp [dropEnd,dropInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,h5]

theorem dropEnd_memory (state : State) (address : BitVec 64) :
    (dropEnd state).getMem address = state.getMem address := by
  simp [dropEnd,dropInstructions,execInstrBr,MachineState.getMem,MachineState.setReg,
    MachineState.setPC]

def doneInstructions : List Instr := [.SD .x10 .x5 8, .JALR .x0 .x1 0]
def doneEnd (state : State) : State := doneInstructions.foldl execInstrBr state

theorem run_done (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*564))
    (access : accessValid (state.getReg .x10+8) 8 = true) :
    Runs Program.image state (doneEnd state) 2 2 := by
  apply run_path doneInstructions [564,565] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [doneInstructions,execInstrBr,pc,MachineState.setPC]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    change (if accessValid (state.getReg .x10+8) 8 then some _ else none) = _
    rw [access]; rfl
  · intro i; fin_cases i <;> rfl

theorem doneEnd_registers (state : State) (reg : Reg) :
    (doneEnd state).getReg reg = state.getReg reg := by
  simp [doneEnd,doneInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC]

theorem doneEnd_pc (state : State) :
    (doneEnd state).pc = state.getReg .x1 &&& ~~~(1#64) := by
  simp [doneEnd,doneInstructions,execInstrBr,MachineState.setReg,MachineState.setMem,
    MachineState.setPC,MachineState.getReg,signExtend12]

theorem doneEnd_memory (state : State) (address : BitVec 64) :
    (doneEnd state).getMem address =
      if address = state.getReg .x10+8#64 then state.getReg .x5 else state.getMem address := by
  simp [doneEnd,doneInstructions,execInstrBr,MachineState.setReg,MachineState.setMem,
    MachineState.setPC,MachineState.getReg,MachineState.getMem,signExtend12]
  rfl

theorem digitEnd_pc (state : State) (count : Nat) (bound : count+1 ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*555))
    (counter : state.getReg .x5 = BitVec.ofNat 64 (count+1)) :
    (digitEnd state).pc =
      if state.getMem (limbAddress (state.getReg .x10) count) = 0#64
      then BitVec.ofNat 64 (4096+4*561) else BitVec.ofNat 64 (4096+4*564) := by
  have nonzero : state.regs .x5 ≠ 0#64 := by
    intro h
    have v := congrArg BitVec.toNat (counter.symm.trans h)
    change (count+1)%2^64=0 at v
    rw [Nat.mod_eq_of_lt (by omega)] at v; omega
  let middle := (digitInstructions.take 5).foldl execInstrBr state
  have pos : middle.pc = BitVec.ofNat 64 (4096+4*560) := by
    simp [middle,digitInstructions,execInstrBr,MachineState.getReg,MachineState.setPC,nonzero,pc]
  have top : middle.getReg .x7 = state.getMem (limbAddress (state.getReg .x10) count) := by
    have result := digitEnd_top state count counter
    change (execInstrBr middle (.BNE .x7 .x0 16)).getReg .x7 = _ at result
    rwa [bne_register] at result
  change (execInstrBr middle (.BNE .x7 .x0 16)).pc = _
  simp only [execInstrBr,top,show middle.getReg .x0=0#64 from rfl,bne_iff_ne]
  split_ifs <;> simp_all [MachineState.setPC,signExtend13]

def zeroInstructions : List Instr :=
  [.BEQ .x5 .x0 32, .SD .x10 .x0 0, .SD .x10 .x5 8, .JALR .x0 .x1 0]
def zeroEnd (state : State) : State := zeroInstructions.foldl execInstrBr state

theorem run_zero (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*555)) (counter : state.getReg .x5 = 0#64)
    (slot : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (zeroEnd state) 4 4 := by
  have rawCounter : state.regs .x5 = 0#64 := counter
  have sign := slotWord_access slot 0 (by decide)
  have length := slotWord_access slot 1 (by decide)
  apply run_path zeroInstructions [555,563,564,565] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [zeroInstructions,execInstrBr,MachineState.getReg,MachineState.setPC,rawCounter,pc,signExtend13]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    · simpa [zeroInstructions,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,rawCounter,signExtend12,wordAddress] using sign
    · simpa [zeroInstructions,ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,
        MachineState.getReg,MachineState.setReg,MachineState.setPC,MachineState.setMem,
        rawCounter,signExtend12,wordAddress] using length
  · intro i; fin_cases i <;> rfl

theorem zeroEnd_registers (state : State) (reg : Reg) :
    (zeroEnd state).getReg reg = state.getReg reg := by
  by_cases h : state.regs .x5 = 0#64 <;>
    simp [zeroEnd,zeroInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setMem,MachineState.setPC,h]

theorem zeroEnd_memory (state : State) (counter : state.getReg .x5 = 0#64) (address : BitVec 64) :
    (zeroEnd state).getMem address =
      if address = state.getReg .x10 ∨ address = state.getReg .x10+8 then 0#64
      else state.getMem address := by
  have rawCounter : state.regs .x5 = 0#64 := counter
  simp [zeroEnd,zeroInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setMem,MachineState.setPC,MachineState.getMem,rawCounter,signExtend12]
  split_ifs <;> simp_all

theorem zeroEnd_pc (state : State) :
    (zeroEnd state).pc = state.getReg .x1 &&& ~~~(1#64) := by
  by_cases h : state.regs .x5 = 0#64 <;>
    simp [zeroEnd,zeroInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setMem,MachineState.setPC,h,signExtend12]

def prologueInstructions : List Instr :=
  [.LD .x5 .x10 8, .ADDI .x6 .x0 256, .BLTU .x6 .x5 (-160)]
def prologueEnd (state : State) : State := prologueInstructions.foldl execInstrBr state

theorem run_prologue (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*552))
    (slot : SlotSafe (state.getReg .x10)) :
    Runs Program.image state (prologueEnd state) 3 3 := by
  have length := slotWord_access slot 1 (by decide)
  apply run_path prologueInstructions [552,553,554] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [prologueInstructions,execInstrBr,MachineState.setPC,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> try rfl
    change (if accessValid (state.getReg .x10+8#64) 8 then some _ else none) = _
    have valid : accessValid (state.getReg .x10+8#64) 8 = true := by simpa [wordAddress] using length
    rw [valid]; rfl
  · intro i; fin_cases i <;> rfl

theorem limb_ne_headers {address : BitVec 64} (slot : SlotSafe address)
    (i : Nat) (bound : i < 256) :
    limbAddress address i ≠ address ∧ limbAddress address i ≠ address+8#64 := by
  have off : 16+8*i ≤ Program.integerBytes := by change 16+8*i≤4096; omega
  have h0 := wordAddress_injective slot (16+8*i) 0 off (by decide)
  have h8 := wordAddress_injective slot (16+8*i) 8 off (by decide)
  constructor
  · intro h
    have eq : wordAddress address (16+8*i) = wordAddress address 0 := by
      simpa [wordAddress,limbAddress] using h
    have := h0.mp eq; omega
  · intro h
    have eq : wordAddress address (16+8*i) = wordAddress address 8 := by
      simpa [wordAddress,limbAddress] using h
    have := h8.mp eq; omega

theorem DigitsAt.frame {start finish : State} {address : BitVec 64} {digits : List Nat}
    (stored : DigitsAt start address digits) (bound : digits.length≤256)
    (slot : SlotSafe address) (frame : MemoryPreserved start finish address) :
    DigitsAt finish address digits := by
  intro i
  obtain ⟨h0,h8⟩ := limb_ne_headers slot i.val (by omega)
  rw [frame _ h0 h8]
  exact stored i

theorem DigitsAt.append_left {state : State} {address : BitVec 64}
    {digits : List Nat} {last : Nat} (stored : DigitsAt state address (digits++[last])) :
    DigitsAt state address digits := by
  intro i
  have h := stored ⟨i.val,by simp⟩
  simpa [List.getElem_append_left i.isLt] using h

/-- The exact postcondition of the loop starting at instruction555. -/
def LoopResult (start finish : State) (negative : Bool) (digits : List Nat) : Prop :=
  (∃ outSign outDigits, Stores finish (start.getReg .x10) outSign outDigits ∧
    signedLimbValue outSign outDigits = signedLimbValue negative digits ∧
    outDigits.length ≤ digits.length) ∧
  RegistersPreserved start finish ∧ MemoryPreserved start finish (start.getReg .x10) ∧
  finish.pc = start.getReg .x1 &&& ~~~(1#64)

theorem loop_normalizes (digits : List Nat) (state : State) (negative : Bool)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*555))
    (counter : state.getReg .x5 = BitVec.ofNat 64 digits.length)
    (sign : state.getMem (state.getReg .x10) = if negative then 1#64 else 0#64)
    (bound : digits.length≤256) (valid : ValidLimbs digits)
    (stored : DigitsAt state (state.getReg .x10) digits)
    (slot : SlotSafe (state.getReg .x10)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps≤8*digits.length+4 ∧ LoopResult state finish negative digits := by
  induction digits using List.reverseRecOn generalizing state negative with
  | nil =>
      refine ⟨zeroEnd state,4,run_zero state pc counter slot,by simp,?_,?_,?_,zeroEnd_pc state⟩
      · refine ⟨false,[],?_,by simp [signedLimbValue,limbValue],by simp⟩
        simp [Stores,zeroEnd_memory state counter,ValidLimbs]
      · intro reg _ _ _; exact zeroEnd_registers state reg
      · intro address h0 h8
        rw [zeroEnd_memory state counter,if_neg (by simp [h0,h8])]
  | append_singleton digits last ih =>
      have len : (digits++[last]).length=digits.length+1 := by simp
      have bound' : digits.length+1≤256 := by simpa using bound
      have count : state.getReg .x5=BitVec.ofNat 64 (digits.length+1) := by simpa using counter
      let scanned := digitEnd state
      have scan := run_digit state digits.length bound' pc count slot
      have regs (reg : Reg) (h6:reg≠.x6)(h7:reg≠.x7) : scanned.getReg reg=state.getReg reg :=
        digitEnd_register_frame state reg h6 h7
      have mem (address : BitVec 64) : scanned.getMem address=state.getMem address :=
        digitEnd_memory state address
      have top : state.getMem (limbAddress (state.getReg .x10) digits.length)=BitVec.ofNat 64 last := by
        have h:=stored ⟨digits.length,by simp⟩
        simpa using h
      have scanpc := digitEnd_pc state digits.length bound' pc count
      rw [top] at scanpc
      have lastBound : last<limbBase := valid last (by simp)
      by_cases lastZero : last=0
      · subst last
        have scanpc' : scanned.pc=BitVec.ofNat 64 (4096+4*561) := by simpa [scanned] using scanpc
        let next := dropEnd scanned
        have step := scan.thenDo (run_drop scanned scanpc')
        have nextCount : next.getReg .x5=BitVec.ofNat 64 digits.length := by
          apply dropEnd_counter
          exact (regs .x5 (by decide) (by decide)).trans count
        have nextReg (reg : Reg)(h5:reg≠.x5)(h6:reg≠.x6)(h7:reg≠.x7) :
            next.getReg reg=state.getReg reg :=
          (dropEnd_register_frame scanned reg h5).trans (regs reg h6 h7)
        have nextMem (address:BitVec 64):next.getMem address=state.getMem address :=
          (dropEnd_memory scanned address).trans (mem address)
        have nextSign : next.getMem (next.getReg .x10)=if negative then 1#64 else 0#64 := by
          rw [nextReg .x10 (by decide) (by decide) (by decide),nextMem,sign]
        have nextStored : DigitsAt next (next.getReg .x10) digits := by
          intro i
          rw [nextReg .x10 (by decide) (by decide) (by decide),nextMem]
          exact stored.append_left i
        have nextSlot : SlotSafe (next.getReg .x10) := by
          rw [nextReg .x10 (by decide) (by decide) (by decide)]; exact slot
        obtain ⟨finish,steps,run,budget,result⟩ := ih next negative (dropEnd_pc scanned scanpc')
          nextCount nextSign (by omega) (fun a ha=>valid a (by simp [ha])) nextStored nextSlot
        refine ⟨finish,8+steps,step.thenDo run,by simp at budget ⊢; omega,?_,?_,?_,?_⟩
        · obtain ⟨outSign,outDigits,good,value,length⟩:=result.1
          refine ⟨outSign,outDigits,?_,?_,by simp; omega⟩
          · simpa only [nextReg .x10 (by decide) (by decide) (by decide)] using good
          · rw [value,signedLimbValue,signedLimbValue,limbValue_append]
            simp [limbValue]
        · intro reg h5 h6 h7
          exact (result.2.1 reg h5 h6 h7).trans (nextReg reg h5 h6 h7)
        · intro address h0 h8
          rw [result.2.2.1 address, nextMem]
          · simpa only [nextReg .x10 (by decide) (by decide) (by decide)] using h0
          · simpa only [nextReg .x10 (by decide) (by decide) (by decide)] using h8
        · simpa only [nextReg .x1 (by decide) (by decide) (by decide)] using result.2.2.2
      · have lastWord : BitVec.ofNat 64 last ≠ 0#64 := by
          intro h; have h:=congrArg BitVec.toNat h
          change last%2^64=0 at h
          rw [Nat.mod_eq_of_lt (by unfold limbBase at lastBound; omega)] at h
          exact lastZero h
        have scanpc' : scanned.pc=BitVec.ofNat 64 (4096+4*564) := by simpa [scanned,lastWord] using scanpc
        have access : accessValid (scanned.getReg .x10+8#64) 8=true := by
          rw [regs .x10 (by decide) (by decide)]
          exact slotWord_access slot 1 (by decide)
        let finish:=doneEnd scanned
        have frame : MemoryPreserved state finish (state.getReg .x10) := by
          intro address h0 h8
          rw [doneEnd_memory,regs .x10 (by decide) (by decide),if_neg h8,mem]
        have preserved : RegistersPreserved state finish := by
          intro reg h5 h6 h7
          exact (doneEnd_registers scanned reg).trans (regs reg h6 h7)
        refine ⟨finish,8,scan.thenDo (run_done scanned scanpc' access),by simp; omega,?_,preserved,frame,?_⟩
        · refine ⟨negative,digits++[last],?_,rfl,le_refl _⟩
          refine ⟨?_,?_,bound,valid,by simp,?_,?_⟩
          · have neq : state.getReg .x10 ≠ state.getReg .x10+8#64 := by bv_decide
            rw [doneEnd_memory,regs .x10 (by decide) (by decide),if_neg neq,mem,sign]
            cases negative <;> rfl
          · change finish.getMem (state.getReg .x10+8#64)=BitVec.ofNat 64 (digits++[last]).length
            rw [doneEnd_memory,regs .x10 (by decide) (by decide),if_pos rfl,
              regs .x5 (by decide) (by decide),counter]
          · simp [lastZero]
          · exact stored.frame bound slot frame
        · rw [doneEnd_pc,regs .x1 (by decide) (by decide)]

theorem prologueEnd_register_frame (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) :
    (prologueEnd state).getReg reg = state.getReg reg := by
  by_cases h : (256#64).ult (state.getMem (state.getReg .x10+8#64)) = true <;>
    simp [prologueEnd,prologueInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,signExtend12] at h ⊢ <;> simp_all

theorem prologueEnd_memory (state : State) (address : BitVec 64) :
    (prologueEnd state).getMem address = state.getMem address := by
  by_cases h : (256#64).ult (state.getMem (state.getReg .x10+8#64)) = true <;>
    simp [prologueEnd,prologueInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.getMem,signExtend12] at h ⊢ <;> simp_all

theorem prologueEnd_counter (state : State) :
    (prologueEnd state).getReg .x5 = state.getMem (state.getReg .x10+8#64) := by
  by_cases h : (256#64).ult (state.getMem (state.getReg .x10+8#64)) = true <;>
    simp [prologueEnd,prologueInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,signExtend12] at h ⊢ <;> simp_all

theorem prologueEnd_pc (state : State) (count : Nat) (bound : count≤256)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*552))
    (length : state.getMem (state.getReg .x10+8#64)=BitVec.ofNat 64 count) :
    (prologueEnd state).pc=BitVec.ofNat 64 (4096+4*555) := by
  have condition : (256#64).ult (state.getMem (state.getReg .x10+8#64))=false := by
    rw [length,BitVec.ult]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show count<2^64 by omega)]
    simp; omega
  have rawCondition : (256#64).ult (state.mem (state.regs .x10+8#64))=false := condition
  simp [prologueEnd,prologueInstructions,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,MachineState.getMem,signExtend12,rawCondition,pc]

/-- The actual callable routine canonicalizes a raw slot without changing its
integer value, uses at most 8*len+7 cycles, and changes only its two headers. -/
theorem run_normalize (state : State) (negative : Bool) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*Program.normalizeIndex))
    (raw : RawStores state (state.getReg .x10) negative digits)
    (slot : SlotSafe (state.getReg .x10)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps≤8*digits.length+7 ∧ LoopResult state finish negative digits := by
  let start := prologueEnd state
  have regs (reg : Reg) (h5:reg≠.x5) (h6:reg≠.x6) : start.getReg reg=state.getReg reg :=
    prologueEnd_register_frame state reg h5 h6
  have mem (address:BitVec 64):start.getMem address=state.getMem address := prologueEnd_memory state address
  have bound : digits.length≤256 := raw.2.2.1
  have length : state.getMem (state.getReg .x10+8#64)=BitVec.ofNat 64 digits.length := raw.2.1
  have count : start.getReg .x5=BitVec.ofNat 64 digits.length :=
    (prologueEnd_counter state).trans length
  have sign : start.getMem (start.getReg .x10)=if negative then 1#64 else 0#64 := by
    rw [regs .x10 (by decide) (by decide),mem]
    exact raw.1
  have stored : DigitsAt start (start.getReg .x10) digits := by
    intro i
    rw [regs .x10 (by decide) (by decide),mem]
    exact raw.2.2.2.2 i
  have safe : SlotSafe (start.getReg .x10) := by rw [regs .x10 (by decide) (by decide)]; exact slot
  obtain ⟨finish,steps,run,budget,result⟩ := loop_normalizes digits start negative
    (prologueEnd_pc state digits.length bound pc length) count sign bound raw.2.2.2.1 stored safe
  refine ⟨finish,3+steps,(run_prologue state pc slot).thenDo run,by omega,?_,?_,?_,?_⟩
  · obtain ⟨outSign,outDigits,good,value,len⟩ := result.1
    exact ⟨outSign,outDigits,by simpa only [regs .x10 (by decide) (by decide)] using good,value,len⟩
  · intro reg h5 h6 h7; exact (result.2.1 reg h5 h6 h7).trans (regs reg h5 h6)
  · intro address h0 h8
    rw [result.2.2.1 address,mem]
    · simpa only [regs .x10 (by decide) (by decide)] using h0
    · simpa only [regs .x10 (by decide) (by decide)] using h8
  · simpa only [regs .x1 (by decide) (by decide)] using result.2.2.2

end HermiteSVP.RiscvCandidate.ProgramNormalize
