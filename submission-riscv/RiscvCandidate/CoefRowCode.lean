import RiscvCandidate.AxpyRun

/-!
Machine segments of the fused coefficient-row loop ("crow") at image indices 242..256 and
268..286: the quotient is decoded once per row and parked in word 0 of work slot 259, then
each coordinate `ν[k][c] -= q·ν[j][c]` (`c < j`) enters the shared fused-update core at its
setup (index 2052) directly, and returns to a three-instruction loop tail.
-/
namespace HermiteSVP.RiscvCandidate.Axpy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem lui515 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (515 : BitVec 20) <<< 12) = 0x203000#64 := by
  decide
theorem slot259 : workSlot 259 = 0x203000#64 := by decide
theorem ext1' : signExtend12 (1 : BitVec 12) = 1#64 := by decide
theorem lui1' : BitVec.signExtend 64 (BitVec.zeroExtend 32 (1 : BitVec 20) <<< 12) = 4096#64 := by
  decide

theorem shl15 (x : BitVec 64) : x <<< (15 : BitVec 6).toNat = x * 32768#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem rowBase_word (k : Nat) (hk : k < 8) :
    BitVec.ofNat 64 k * 32768#64 + 1310720#64 = workSlot (64 + 8 * k) := by
  unfold workSlot indexedSlot Program.basisBase; bv_omega

theorem rowSource_word (k j c : Nat) (hk : k < 8) (hj : j < 8) (hc : c < 8) :
    workSlot (64 + 8 * k + c) + (BitVec.ofNat 64 j - BitVec.ofNat 64 k) * 32768#64 =
      workSlot (64 + 8 * j + c) := by
  unfold workSlot indexedSlot Program.basisBase; bv_omega

theorem rowNext_word (k c : Nat) (hk : k < 8) (hc : c < 8) :
    workSlot (64 + 8 * k + c) + 4096#64 = workSlot (64 + 8 * k + (c + 1)) := by
  unfold workSlot indexedSlot Program.basisBase; bv_omega

/-! ### Prologue (242..256) -/

def cproInstructions : List Instr :=
  [.LUI .x5 528, .LD .x6 .x5 0, .LD .x7 .x5 8, .LD .x9 .x5 16,
   .SUB .x7 .x0 .x7, .AND .x9 .x9 .x7, .SUB .x6 .x0 .x6, .XOR .x9 .x9 .x6, .SUB .x9 .x9 .x6,
   .LUI .x5 515, .SD .x5 .x9 0, .SLLI .x10 .x19 15, .LUI .x15 320, .ADD .x10 .x10 .x15, .JAL .x0 48]
def cproEnd (state : State) : State := cproInstructions.foldl execInstrBr state

theorem cproEnd_fields (state : State) (k : Nat) (hk : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 242))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) :
    (cproEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 268) ∧
    (cproEnd state).getReg .x10 = workSlot (64 + 8 * k) ∧
    (∀ address, (cproEnd state).getMem address =
      if address = workSlot 259 then MainExecution.shortWord state (workSlot 272) else state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x15 →
      (cproEnd state).getReg reg = state.getReg reg) := by
  simp only [cproEnd, cproInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq,
    ↓reduceIte, pc, rk, lui528, lui515, lui320, slot272, slot259, MainExecution.shortWord, reg_zero,
    ext0, BitVec.add_zero, shl15]
  refine ⟨by first | (simp [signExtend21]; done) | (simp [signExtend21]; rfl) | bv_omega,
    rowBase_word k hk, fun _ => ?_, ?_⟩
  · first | rfl | trivial
  · intro reg h5 h6 h7 h9 h10 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_cpro (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 242)) :
    Runs Program.image state (cproEnd state) 15 15 := by
  apply run_path cproInstructions [242,243,244,245,246,247,248,249,250,251,252,253,254,255,256] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cproInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem,
        pc] <;> first | bv_omega | (simp [signExtend21]; done) | rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | rfl
      | (refine slot_load _ _ _ _ 272 (by decide) ?_ (by decide)
         simp [cproInstructions, execInstrBr, reg_pc, reg_set, lui528, slot272]; done)
      | (refine store_valid _ _ _ _ 259 0 (by decide) (by decide) (by decide) ?_
         simp [cproInstructions, execInstrBr, reg_pc, reg_set, lui528, lui515, slot259, wordAddress_zero, ext0]
         first | done | decide)
  · intro i; fin_cases i <;> rfl

/-! ### Per-coordinate head (268..281) -/

def cbodyInstructions : List Instr :=
  [.SUB .x11 .x20 .x19, .SLLI .x11 .x11 15, .ADD .x11 .x10 .x11,
   .LD .x5 .x10 0, .LD .x6 .x11 0, .XOR .x7 .x5 .x6, .ADDI .x7 .x7 (BitVec.ofInt 12 (-1)),
   .LUI .x9 515, .LD .x9 .x9 0, .XOR .x9 .x9 .x7, .SUB .x9 .x9 .x7,
   .LD .x12 .x10 8, .LD .x13 .x11 8, .JAL .x1 7084]
def cbodyEnd (state : State) : State := cbodyInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem cbodyEnd_fields (state : State) (k j c : Nat) (q : ℤ) (sigma rho : Bool) (LT LS : Nat)
    (hk : k < 8) (hj : j < 8) (hc : c < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 268))
    (r10 : state.getReg .x10 = workSlot (64 + 8 * k + c))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (mq : state.getMem (workSlot 259) = BitVec.ofInt 64 q)
    (mT : state.getMem (workSlot (64 + 8 * k + c)) = bitWord sigma)
    (mS : state.getMem (workSlot (64 + 8 * j + c)) = bitWord rho)
    (mLT : state.getMem (workSlot (64 + 8 * k + c) + 8#64) = BitVec.ofNat 64 LT)
    (mLS : state.getMem (workSlot (64 + 8 * j + c) + 8#64) = BitVec.ofNat 64 LS) :
    (cbodyEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2052) ∧
    (cbodyEnd state).getReg .x11 = workSlot (64 + 8 * j + c) ∧
    (cbodyEnd state).getReg .x5 = bitWord sigma ∧
    (cbodyEnd state).getReg .x9 = BitVec.ofInt 64 (effective q sigma rho) ∧
    (cbodyEnd state).getReg .x12 = BitVec.ofNat 64 LT ∧
    (cbodyEnd state).getReg .x13 = BitVec.ofNat 64 LS ∧
    (cbodyEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 282) ∧
    (∀ address, (cbodyEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → (cbodyEnd state).getReg reg = state.getReg reg) := by
  have src := rowSource_word k j c hk hj hc
  simp only [cbodyEnd, cbodyInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, rk, rj, lui515,
    ext0, ext8, BitVec.add_zero, shl15, src, ← slot259, mq, mT, mS, mLT, mLS]
  refine ⟨by first | (simp [signExtend21]; done) | (simp [signExtend21]; rfl) | bv_omega,
    by first | rfl | trivial, by first | rfl | trivial, effective_word q sigma rho,
    by first | rfl | trivial, by first | rfl | trivial, by first | rfl | decide | bv_omega,
    fun _ => trivial, ?_⟩
  intro reg h1 h5 h6 h7 h9 h11 h12 h13; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_cbody (state : State) (k j c : Nat) (hk : k < 8) (hj : j < 8) (hc : c < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 268))
    (r10 : state.getReg .x10 = workSlot (64 + 8 * k + c))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k) (rj : state.getReg .x20 = BitVec.ofNat 64 j) :
    Runs Program.image state (cbodyEnd state) 14 14 := by
  have src := rowSource_word k j c hk hj hc
  apply run_path cbodyInstructions [268,269,270,271,272,273,274,275,276,277,278,279,280,281] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cbodyInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;>
      first | bv_omega | (simp [signExtend21]; done) | rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | (refine slot_load _ _ _ _ (64 + 8 * k + c) (by omega) ?_ (by decide)
         simp [cbodyInstructions, execInstrBr, reg_pc, reg_set, r10, rk, rj]
         first | done | (unfold workSlot indexedSlot Program.basisBase; bv_omega))
      | (refine slot_load _ _ _ _ (64 + 8 * j + c) (by omega) ?_ (by decide)
         simp [cbodyInstructions, execInstrBr, reg_pc, reg_set, r10, rk, rj]
         first | done | (unfold workSlot indexedSlot Program.basisBase; bv_omega))
      | (refine slot_load _ _ _ _ 259 (by decide) ?_ (by decide)
         simp [cbodyInstructions, execInstrBr, reg_pc, reg_set, lui515, slot259]; done)
      | rfl
  · intro i; fin_cases i <;> rfl

/-! ### Loop tail (282..286) -/

def cctlInstructions : List Instr := [.LUI .x5 1, .ADD .x10 .x10 .x5, .ADDI .x21 .x21 1]
def cctlEnd (state : State) : State := cctlInstructions.foldl execInstrBr state

theorem cctlEnd_fields (state : State) (k c : Nat) (hk : k < 8) (hc : c < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 282))
    (r10 : state.getReg .x10 = workSlot (64 + 8 * k + c))
    (r21 : state.getReg .x21 = BitVec.ofNat 64 c) :
    (cctlEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 285) ∧
    (cctlEnd state).getReg .x10 = workSlot (64 + 8 * k + (c + 1)) ∧
    (cctlEnd state).getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
    (∀ address, (cctlEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x10 → reg ≠ .x21 → (cctlEnd state).getReg reg = state.getReg reg) := by
  simp only [cctlEnd, cctlInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r21, lui1', ext1']
  refine ⟨by bv_omega, rowNext_word k c hk hc, by bv_omega, fun _ => trivial, ?_⟩
  intro reg h5 h10 h21; cases reg <;> simp_all [reg_zero]

theorem run_cctl (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 282)) :
    Runs Program.image state (cctlEnd state) 3 3 := by
  apply run_path cctlInstructions [282,283,284] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cctlInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem run_cbltu_taken (state : State) (rs1 rs2 : Reg)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 285))
    (decoded : (Program.image.code[285]?).bind decodeInstruction =
      some (.base (.BLTU rs1 rs2 (BitVec.ofInt 13 (-68)))))
    (less : BitVec.ult (state.getReg rs1) (state.getReg rs2) = true) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * 268))) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state 285 _ (by decide) pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * 268))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, less, ↓reduceIte, pc]
      congr 2)
  simpa [instructionCycles] using h

theorem run_cbltu_fall (state : State) (rs1 rs2 : Reg)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 285))
    (decoded : (Program.image.code[285]?).bind decodeInstruction =
      some (.base (.BLTU rs1 rs2 (BitVec.ofInt 13 (-68)))))
    (notLess : BitVec.ult (state.getReg rs1) (state.getReg rs2) = false) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * 286))) 1 1 := by
  have h := Runs.ordinary (fetch_of_code _ state 285 _ (by decide) pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * 286))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, notLess,
        Bool.false_eq_true, ↓reduceIte, pc]
      congr 2)
  simpa [instructionCycles] using h

/-! ### Fused pivot update (286 → 197..211 → 288) -/

theorem shl12 (x : BitVec 64) : x <<< (12 : BitVec 6).toNat = x * 4096#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem pvSource_word (index : Nat) (hi : index ≤ 8) :
    BitVec.ofNat 64 index * 4096#64 + 0x1c0000#64 = workSlot (192 + index) := by
  unfold workSlot indexedSlot Program.basisBase; bv_omega

def cpvInstructions : List Instr :=
  [.SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15,
   .LD .x5 .x10 0, .LD .x6 .x11 0, .XOR .x7 .x5 .x6, .ADDI .x7 .x7 (BitVec.ofInt 12 (-1)),
   .LUI .x9 515, .LD .x9 .x9 0, .XOR .x9 .x9 .x7, .SUB .x9 .x9 .x7,
   .LD .x12 .x10 8, .LD .x13 .x11 8, .JAL .x1 7368]
def cpvEnd (state : State) : State := cpvInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem cpvEnd_fields (state : State) (T index : Nat) (q : ℤ) (sigma rho : Bool) (LT LS : Nat)
    (hi : index ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 197))
    (r10 : state.getReg .x10 = workSlot T)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 index)
    (mq : state.getMem (workSlot 259) = BitVec.ofInt 64 q)
    (mT : state.getMem (workSlot T) = bitWord sigma)
    (mS : state.getMem (workSlot (192 + index)) = bitWord rho)
    (mLT : state.getMem (workSlot T + 8#64) = BitVec.ofNat 64 LT)
    (mLS : state.getMem (workSlot (192 + index) + 8#64) = BitVec.ofNat 64 LS) :
    (cpvEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2052) ∧
    (cpvEnd state).getReg .x11 = workSlot (192 + index) ∧
    (cpvEnd state).getReg .x5 = bitWord sigma ∧
    (cpvEnd state).getReg .x9 = BitVec.ofInt 64 (effective q sigma rho) ∧
    (cpvEnd state).getReg .x12 = BitVec.ofNat 64 LT ∧
    (cpvEnd state).getReg .x13 = BitVec.ofNat 64 LS ∧
    (cpvEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 211) ∧
    (∀ address, (cpvEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x15 → (cpvEnd state).getReg reg = state.getReg reg) := by
  have src := pvSource_word index hi
  simp only [cpvEnd, cpvInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r24, lui515, lui448,
    ext0, ext8, BitVec.add_zero, shl12, src, ← slot259, mq, mT, mS, mLT, mLS]
  refine ⟨by first | (simp [signExtend21]; done) | (simp [signExtend21]; rfl) | bv_omega,
    by first | rfl | trivial, by first | rfl | trivial, effective_word q sigma rho,
    by first | rfl | trivial, by first | rfl | trivial, by first | rfl | decide | bv_omega,
    fun _ => trivial, ?_⟩
  intro reg h1 h5 h6 h7 h9 h11 h12 h13 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_cpv (state : State) (T index : Nat) (hT : T < 288) (hi : index ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 197))
    (r10 : state.getReg .x10 = workSlot T)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 index) :
    Runs Program.image state (cpvEnd state) 14 14 := by
  have src := pvSource_word index hi
  apply run_path cpvInstructions [197,198,199,200,201,202,203,204,205,206,207,208,209,210] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cpvInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;>
      first | bv_omega | (simp [signExtend21]; done) | rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> first
      | (refine slot_load _ _ _ _ T hT ?_ (by decide)
         simp [cpvInstructions, execInstrBr, reg_pc, reg_set, r10]; done)
      | (refine slot_load _ _ _ _ (192 + index) (by omega) ?_ (by decide)
         simp [cpvInstructions, execInstrBr, reg_pc, reg_set, r24, lui448]
         first | done | (unfold workSlot indexedSlot Program.basisBase; bv_omega))
      | (refine slot_load _ _ _ _ 259 (by decide) ?_ (by decide)
         simp [cpvInstructions, execInstrBr, reg_pc, reg_set, lui515, slot259]; done)
      | rfl
  · intro i; fin_cases i <;> rfl

end HermiteSVP.RiscvCandidate.Axpy
