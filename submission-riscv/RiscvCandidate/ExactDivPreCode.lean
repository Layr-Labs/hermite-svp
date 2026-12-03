import RiscvCandidate.ExactDivWork
import RiscvCandidate.ProgramFast

/-!
Machine segments of the prepared exact-division entry (image words 3291..3323).

A later division by the divisor of the most recent full exact division calls 3291.
The entry loads the numerator length, takes the zero path at 1496 for a zero
numerator, writes the sign, and reads the trailing bit count and the address of the
first nonzero divisor limb from the cache in slot 281. It extracts the numerator
window through the fast extraction block, loads the cached inverse and the end
address of the shifted divisor digits, and jumps to the column setup at 1841.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem preLoad_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3291)) :
    (entryLoad state).pc = BitVec.ofNat 64 (4096 + 4 * 3292) ∧
    (entryLoad state).getReg .x13 = state.getMem (state.getReg .x11 + 8#64) ∧
    (∀ address, (entryLoad state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (entryLoad state).getReg reg = state.getReg reg) := by
  simp only [entryLoad, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, ext8]
  refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun _ => by first | rfl | trivial, ?_⟩
  intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_preLoad (state : State) (num : Nat) (hn : num < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3291)) (r11 : state.getReg .x11 = workSlot num) :
    Runs Program.image state (entryLoad state) 1 1 :=
  Runs.ordinary (fetch_fast _ _ 3291 (.base (.LD .x13 .x11 8)) (by decide) pc rfl)
    (load_valid state .x13 .x11 8 num 8 hn rfl (by decide) (by rw [r11]; rfl))

/-- First part of the entry setup (3294..3308): sign, lengths, cached shift and limb address. -/
def preA1Instructions : List Instr :=
  [.LD .x5 .x11 0, .SD .x10 .x5 0, .ADDI .x3 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x3 .x3 32,
   .LD .x14 .x12 8, .SUB .x15 .x13 .x14, .ADDI .x15 .x15 1, .LUI .x8 538,
   .LD .x4 .x8 (BitVec.ofInt 12 (-8)), .LD .x6 .x8 (BitVec.ofInt 12 (-16)), .SUB .x6 .x6 .x12,
   .ADD .x6 .x6 .x11, .SLLI .x13 .x13 3, .ADD .x13 .x13 .x11, .ADDI .x7 .x13 16]
def preA1End (state : State) : State := preA1Instructions.foldl execInstrBr state

/-- Second part (3309..3316): drop the window's top limb when the numerator's top limb is below
the divisor's, scale the window to bytes, and test for a window of at most two limbs. -/
def preA2Instructions : List Instr :=
  [.SLLI .x9 .x14 3, .ADD .x9 .x9 .x12, .LD .x9 .x9 8, .LD .x8 .x13 8, .SLTU .x8 .x8 .x9,
   .SUB .x15 .x15 .x8, .SLLI .x15 .x15 3, .SLTIU .x8 .x15 17]
def preA2End (state : State) : State := preA2Instructions.foldl execInstrBr state

/-- Third part (3557..3559, reached through the jump at 3318): the window pointers and the
extraction call. -/
def preA3Instructions : List Instr :=
  [.ADDI .x9 .x10 16, .ADD .x11 .x9 .x15, .JAL .x5 (BitVec.ofInt 21 (-4860))]
def preA3End (state : State) : State := preA3Instructions.foldl execInstrBr state

theorem cacheLoad8 : 0x21A000#64 + (0#64 - 8#64) = cAddr 4088 := by decide
theorem cacheLoad16 : 0x21A000#64 + (0#64 - 16#64) = cAddr 4080 := by decide
theorem cacheLoad24 : 0x21A000#64 + (0#64 - 24#64) = cAddr 4072 := by decide
theorem cacheLoad32 : 0x21A000#64 + (0#64 - 32#64) = cAddr 4064 := by decide
theorem extM1 : signExtend12 (BitVec.ofInt 12 (-1)) = 0#64 - 1#64 := by decide
theorem extOne : signExtend12 (1 : BitVec 12) = 1#64 := by decide

theorem preA1End_fields (state : State) (dest num den N D : Nat) (hN : N < 2 ^ 20) (hD : D ≤ N)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3294))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (r12 : state.getReg .x12 = workSlot den) (r13 : state.getReg .x13 = BitVec.ofNat 64 N)
    (dlen : state.getMem (workSlot den + 8#64) = BitVec.ofNat 64 D)
    (apart : ¬ (workSlot den + 8#64 = workSlot dest))
    (apart1 : ¬ (cAddr 4088 = workSlot dest)) (apart2 : ¬ (cAddr 4080 = workSlot dest)) :
    (preA1End state).pc = BitVec.ofNat 64 (4096 + 4 * 3309) ∧
    (preA1End state).getReg .x3 = mask32 ∧
    (preA1End state).getReg .x4 = state.getMem (cAddr 4088) ∧
    (preA1End state).getReg .x6 = state.getMem (cAddr 4080) - workSlot den + workSlot num ∧
    (preA1End state).getReg .x7 = wordAddress (workSlot num) (16 + 8 * N) ∧
    (preA1End state).getReg .x13 = wordAddress (workSlot num) (8 * N) ∧
    (preA1End state).getReg .x14 = BitVec.ofNat 64 D ∧
    (preA1End state).getReg .x15 = BitVec.ofNat 64 (N - D + 1) ∧
    (∀ address, (preA1End state).getMem address =
      if address = workSlot dest then state.getMem (workSlot num) else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (preA1End state).getReg reg = state.getReg reg) := by
  simp only [preA1End, preA1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, pc_setReg,
    reduceCtorEq, ↓reduceIte, pc, r10, r11, r12, r13, ext0, ext8, ext16, extM1, extOne, extN8, extN16, BitVec.add_zero,
    lui538, cacheLoad8, cacheLoad16, apart, apart1, apart2, dlen, shl3, wordAddress]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  all_goals try (unfold mask32; decide)
  all_goals try bv_omega
  intro reg h3 h4 h5 h6 h7 h8 h13 h14 h15; cases reg <;> simp_all [reg_zero]

theorem run_preA1 (state : State) (dest num den : Nat) (hd : dest < 288) (hn : num < 288) (hv : den < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3294))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (r12 : state.getReg .x12 = workSlot den) :
    Runs Program.image state (preA1End state) 15 15 := by
  apply run_path preA1Instructions
    [3294,3295,3296,3297,3298,3299,3300,3301,3302,3303,3304,3305,3306,3307,3308]
    state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [preA1Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.setMem, pc] <;>
      bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · exact load_valid _ _ _ _ num 0 hn rfl (by decide) (by simp [preA1Instructions, r11, ext0', wordAddress])
    · exact store_valid _ _ _ _ dest 0 hd rfl (by decide)
        (by simp [preA1Instructions, execInstrBr, reg_pc, reg_set, r10, ext0', wordAddress])
    · rfl
    · rfl
    · exact load_valid _ _ _ _ den 8 hv rfl (by decide)
        (by simp [preA1Instructions, execInstrBr, reg_pc, reg_set, reg_setMem, r12, ext8', wordAddress])
    · rfl
    · rfl
    · rfl
    · refine load_valid _ _ _ _ 281 4088 (by decide) (by decide) (by decide) ?_
      simp only [preA1Instructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem, lui538, extN8,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, cacheLoad8]
      rfl
    · refine load_valid _ _ _ _ 281 4080 (by decide) (by decide) (by decide) ?_
      simp only [preA1Instructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem, lui538, extN16,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, cacheLoad16]
      rfl
    all_goals rfl
  · intro i; fin_cases i <;> rfl

theorem ext17 : signExtend12 (17 : BitVec 12) = 17#64 := by decide

theorem preA2End_fields (state : State) (dest num den N D nT dT : Nat)
    (hd : dest < 288) (hn : num < 288) (hv : den < 288)
    (hD1 : 1 ≤ D) (hD : D ≤ N) (hN : N ≤ 256) (hnT : nT < 2 ^ 32) (hdT : dT < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3309))
    (r12 : state.getReg .x12 = workSlot den)
    (r13 : state.getReg .x13 = wordAddress (workSlot num) (8 * N))
    (r14 : state.getReg .x14 = BitVec.ofNat 64 D) (r15 : state.getReg .x15 = BitVec.ofNat 64 (N - D + 1))
    (ntop : state.getMem (wordAddress (workSlot num) (16 + 8 * (N - 1))) = BitVec.ofNat 64 nT)
    (dtop : state.getMem (wordAddress (workSlot den) (16 + 8 * (D - 1))) = BitVec.ofNat 64 dT) :
    (preA2End state).pc = BitVec.ofNat 64 (4096 + 4 * 3317) ∧
    (preA2End state).getReg .x15 = BitVec.ofNat 64 (8 * (N - D + 1 - (if nT < dT then 1 else 0))) ∧
    (preA2End state).getReg .x8 = (if N - D + 1 - (if nT < dT then 1 else 0) ≤ 2 then 1#64 else 0#64) ∧
    (∀ address, (preA2End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x15 →
      (preA2End state).getReg reg = state.getReg reg) := by
  have ult : (BitVec.ofNat 64 nT).ult (BitVec.ofNat 64 dT) = decide (nT < dT) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have x15v : (BitVec.ofNat 64 (N - D + 1) - (if decide (nT < dT) = true then (1 : BitVec 64) else 0)) * 8#64 =
      BitVec.ofNat 64 (8 * (N - D + 1 - (if nT < dT then 1 else 0))) := by
    by_cases lt : nT < dT
    · simp only [lt, decide_true, if_true]; bv_omega
    · simp only [lt, decide_false, Bool.false_eq_true, if_false]; bv_omega
  have x8v : (if (BitVec.ofNat 64 (8 * (N - D + 1 - (if nT < dT then 1 else 0)))).ult 17#64 = true
      then (1 : BitVec 64) else 0) = (if N - D + 1 - (if nT < dT then 1 else 0) ≤ 2 then 1#64 else 0#64) := by
    by_cases h : N - D + 1 - (if nT < dT then 1 else 0) ≤ 2
    · have u : (BitVec.ofNat 64 (8 * (N - D + 1 - (if nT < dT then 1 else 0)))).ult 17#64 = true := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by split <;> omega)]; norm_num; omega
      rw [u, if_pos rfl, if_pos h]; rfl
    · have u : (BitVec.ofNat 64 (8 * (N - D + 1 - (if nT < dT then 1 else 0)))).ult 17#64 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by split <;> omega)]; norm_num; omega
      rw [u, if_neg (by simp), if_neg h]; rfl
  simp only [preA2End, preA2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r12, r13, r14, r15,
    ext8, ext17, shl3, dtop_address den D hv hD1 (by omega), ntop_address num N hn (by omega) hN,
    dtop, ntop, ult]
  refine ⟨?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  · rfl
  · exact x15v
  · rw [x15v]; exact x8v
  · intro reg h8 h9 h15; cases reg <;> simp_all [reg_zero]

theorem run_preA2 (state : State) (num den N D : Nat) (hn : num < 288) (hv : den < 288)
    (hD1 : 1 ≤ D) (hD : D ≤ N) (hN : N ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3309))
    (r12 : state.getReg .x12 = workSlot den)
    (r13 : state.getReg .x13 = wordAddress (workSlot num) (8 * N))
    (r14 : state.getReg .x14 = BitVec.ofNat 64 D) :
    Runs Program.image state (preA2End state) 8 8 := by
  apply run_path preA2Instructions [3309,3310,3311,3312,3313,3314,3315,3316] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [preA2Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · rfl
    · rfl
    · refine load_valid _ _ _ _ den (16 + 8 * (D - 1)) hv (by omega) (by omega) ?_
      simp only [preA2Instructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, r12, r14, shl3, ext8']
      exact dtop_address den D hv hD1 (by omega)
    · refine load_valid _ _ _ _ num (16 + 8 * (N - 1)) hn (by omega) (by omega) ?_
      simp only [preA2Instructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, r13, ext8']
      exact ntop_address num N hn (by omega) hN
    all_goals rfl
  · intro i; fin_cases i <;> rfl

theorem preA3End_fields (state : State) (dest Q : Nat) (hd : dest < 288) (hQ : Q ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3557))
    (r10 : state.getReg .x10 = workSlot dest) (r15 : state.getReg .x15 = BitVec.ofNat 64 (8 * Q)) :
    (preA3End state).pc = BitVec.ofNat 64 (4096 + 4 * 2344) ∧
    (preA3End state).getReg .x5 = BitVec.ofNat 64 (4096 + 4 * 3560) ∧
    (preA3End state).getReg .x9 = wordAddress (workSlot dest) 16 ∧
    (preA3End state).getReg .x11 = wordAddress (workSlot dest) (16 + 8 * Q) ∧
    (∀ address, (preA3End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x9 → reg ≠ .x11 →
      (preA3End state).getReg reg = state.getReg reg) := by
  simp only [preA3End, preA3Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r10, r15, ext16']
  refine ⟨?_, ?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  all_goals try (simp [signExtend21]; done)
  all_goals try (first | rfl | trivial | (simp [signExtend21]; rfl))
  · unfold wordAddress; rw [BitVec.add_assoc, ext16, BitVec.ofNat_add_ofNat]
  · intro reg h5 h9 h11; cases reg <;> simp_all [reg_zero]

theorem run_preA3 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3557)) :
    Runs Program.image state (preA3End state) 3 3 := by
  apply run_path preA3Instructions [3557, 3558, 3559] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [preA3Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def preBInstructions : List Instr :=
  [.ADDI .x14 .x11 0, .LUI .x8 538, .LD .x7 .x8 (BitVec.ofInt 12 (-24)), .LD .x11 .x8 (BitVec.ofInt 12 (-32)),
   .JAL .x0 (BitVec.ofInt 21 (-6892))]
def preBEnd (state : State) : State := preBInstructions.foldl execInstrBr state

theorem preBEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3560)) :
    (preBEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 1841) ∧
    (preBEnd state).getReg .x14 = state.getReg .x11 ∧
    (preBEnd state).getReg .x7 = state.getMem (cAddr 4072) ∧
    (preBEnd state).getReg .x11 = state.getMem (cAddr 4064) ∧
    (∀ address, (preBEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x14 →
      (preBEnd state).getReg reg = state.getReg reg) := by
  simp only [preBEnd, preBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero,
    lui538, extN24, extN32, cacheLoad24, cacheLoad32]
  refine ⟨?_, ?_, ?_, ?_, fun _ => by first | rfl | trivial, ?_⟩
  all_goals try (simp [signExtend21]; done)
  all_goals try (first | rfl | trivial | (simp [signExtend21]; rfl))
  intro reg h7 h8 h11 h14; cases reg <;> simp_all [reg_zero]

theorem run_preB (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3560)) :
    Runs Program.image state (preBEnd state) 5 5 := by
  apply run_path preBInstructions [3560, 3561, 3562, 3563, 3564] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [preBInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · rfl
    · rfl
    · refine load_valid _ _ _ _ 281 4072 (by decide) (by decide) (by decide) ?_
      simp only [preBInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, lui538, extN24,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, cacheLoad24]
      rfl
    · refine load_valid _ _ _ _ 281 4064 (by decide) (by decide) (by decide) ?_
      simp only [preBInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, lui538, extN32,
        List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte, cacheLoad32]
      rfl
    · rfl
  · intro i; fin_cases i <;> rfl

theorem relocate (X Y c : BitVec 64) : X + c - X + Y = Y + c := by
  rw [BitVec.add_comm X c, BitVec.add_sub_cancel, BitVec.add_comm]

end HermiteSVP.RiscvCandidate.ExactDiv
