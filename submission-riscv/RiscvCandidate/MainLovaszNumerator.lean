import RiscvCandidate.MainLovaszCalls
import RiscvCandidate.ProgramSetWordStored

/-!
The right side of the Lovász test multiplies `d_k²` by the index-dependent
numerator `p_k`. Instruction 329 jumps to a short block at the end of the image.
It extracts byte `k` of the packed constant `0x2C4848484C525900`, stores it as an
integer in work slot 257 through `set_word`, prepares the multiplication
arguments, and returns to the original multiplication call at instruction 332.
-/
namespace HermiteSVP.RiscvCandidate.MainLovasz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ProgramSetWord
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reg_set (state : State) (dst reg : Reg) (word : BitVec 64) :
    (state.setReg dst word).getReg reg =
      if reg = .x0 then 0 else if reg = dst then word else state.getReg reg := by
  cases reg <;> cases dst <;> simp [MachineState.setReg, MachineState.getReg]
private theorem pc_set (state : State) (word : BitVec 64) : (state.setPC word).pc = word := rfl
private theorem reg_pc (state : State) (word : BitVec 64) (reg : Reg) :
    (state.setPC word).getReg reg = state.getReg reg := rfl
private theorem mem_pc (state : State) (word address : BitVec 64) :
    (state.setPC word).getMem address = state.getMem address := rfl
private theorem reg_zero (state : State) : state.getReg .x0 = 0#64 := rfl

theorem WorkEffect.mono {a b : State} {small large : List Nat} (effect : WorkEffect a b small)
    (inside : ∀ x ∈ small, x ∈ large) : WorkEffect a b large :=
  ⟨effect.main, fun index bound outside => effect.memory index bound (fun h => outside (inside _ h))⟩

def numeratorInstructions : List Instr :=
  [.JAL .x0 3948, .SLLI .x5 .x19 3, .LUI .x11 181381, .ADDI .x11 .x11 (BitVec.ofInt 12 (-1976)),
   .SLLI .x11 .x11 32, .LUI .x6 312614, .ADDI .x6 .x6 (BitVec.ofInt 12 (-1792)),
   .ADD .x11 .x11 .x6, .SRL .x11 .x11 .x5, .ANDI .x11 .x11 255, .LUI .x10 513,
   .JAL .x1 (BitVec.ofInt 21 (-3168))]
def numeratorSetup (state : State) : State := numeratorInstructions.foldl execInstrBr state

theorem run_numeratorSetup (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 329)) :
    Runs Program.image state (numeratorSetup state) 12 12 := by
  apply run_path numeratorInstructions
    [329,1316,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [numeratorInstructions, execInstrBr, MachineState.setPC, MachineState.setReg,
        signExtend21, pc] <;> rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

private theorem packed_byte (k : Nat) (positive : 0 < k) (bound : k < 8) :
    (((BitVec.ofNat 64 0x2C485000 + signExtend12 (BitVec.ofInt 12 (-1976))) <<< 32 +
        (BitVec.ofNat 64 0x4C526000 + signExtend12 (BitVec.ofInt 12 (-1792)))) >>>
        ((BitVec.ofNat 64 k <<< 3).toNat % 64)) &&& signExtend12 255 =
      BitVec.ofNat 64 (lovaszNumerator k) := by
  interval_cases k <;> decide

theorem numeratorSetup_fields (state : State) (k : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 329))
    (index : state.getReg .x19 = BitVec.ofNat 64 k) (positive : 0 < k) (bound : k < 8) :
    (numeratorSetup state).pc = BitVec.ofNat 64 (4096 + 4 * 534) ∧
    (numeratorSetup state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 1327) ∧
    (numeratorSetup state).getReg .x10 = workSlot 257 ∧
    (numeratorSetup state).getReg .x11 = BitVec.ofNat 64 (lovaszNumerator k) ∧
    (∀ address, (numeratorSetup state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x10 → reg ≠ .x11 →
      (numeratorSetup state).getReg reg = state.getReg reg) := by
  have byte := packed_byte k positive bound
  simp only [numeratorSetup, numeratorInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc, index]
  refine ⟨(by first | rfl | (simp [signExtend21]; done) | (simp [signExtend21]; rfl)), (by first | rfl | (simp [signExtend21]; done) | (simp [signExtend21]; rfl)), by rfl, ?_,
    (by intro address; trivial), ?_⟩
  · simpa using byte
  · intro reg h1 h5 h6 h10 h11
    cases reg <;> simp_all [reg_zero]

def numeratorTailInstructions : List Instr :=
  [.LUI .x10 515, .LUI .x11 512, .LUI .x12 513, .JAL .x0 (BitVec.ofInt 21 (-3992)), .JAL .x1 1500]
def numeratorTail (state : State) : State := numeratorTailInstructions.foldl execInstrBr state

theorem run_numeratorTail (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1327)) :
    Runs Program.image state (numeratorTail state) 5 5 := by
  apply run_path numeratorTailInstructions [1327,1328,1329,1330,332] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [numeratorTailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg,
        signExtend21, pc] <;> rfl
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem numeratorTail_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1327)) :
    (numeratorTail state).pc = BitVec.ofNat 64 (4096 + 4 * 707) ∧
    (numeratorTail state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 333) ∧
    (numeratorTail state).getReg .x10 = workSlot 259 ∧
    (numeratorTail state).getReg .x11 = workSlot 256 ∧
    (numeratorTail state).getReg .x12 = workSlot 257 ∧
    (∀ address, (numeratorTail state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
      (numeratorTail state).getReg reg = state.getReg reg) := by
  simp only [numeratorTail, numeratorTailInstructions, List.foldl_cons, List.foldl_nil,
    execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, pc]
  refine ⟨(by first | rfl | (simp [signExtend21]; done) | (simp [signExtend21]; rfl)), (by first | rfl | (simp [signExtend21]; done) | (simp [signExtend21]; rfl)), by rfl, by rfl, by rfl,
    (by intro address; trivial), ?_⟩
  intro reg h1 h10 h11 h12
  cases reg <;> simp_all [reg_zero]

/-- The set_word call writes only work slot 257. -/
theorem numeratorWord_effect (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 534))
    (slot : state.getReg .x10 = workSlot 257) :
    WorkEffect state (wordEnd state) [257] := by
  have fields := wordEnd_fields state pc
  refine ⟨?_, ?_⟩
  · intro reg saved
    apply fields.2.1 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  · intro index inside outside offset bound
    have different : index ≠ 257 := by simpa using outside
    have disjoint := workSlot_disjoint index 257 inside (by decide) different
    have safe := workSlot_safe index inside
    have targetSafe := workSlot_safe 257 (by decide)
    rw [fields.2.2, slot]
    have h0 := wordAddress_separate safe targetSafe disjoint offset 0 bound (show 0 < 4096 by decide)
    have h8 := wordAddress_separate safe targetSafe disjoint offset 8 bound (show 8 < 4096 by decide)
    have h16 := wordAddress_separate safe targetSafe disjoint offset 16 bound (show 16 < 4096 by decide)
    have h24 := wordAddress_separate safe targetSafe disjoint offset 24 bound (show 24 < 4096 by decide)
    unfold wordAddress at h0 h8 h16 h24 ⊢
    simp only [BitVec.add_zero] at h0
    simp [h0, h8, h16, h24]

theorem numeratorWord_stores (state : State) (k : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 534))
    (slot : state.getReg .x10 = workSlot 257)
    (value : state.getReg .x11 = BitVec.ofNat 64 (lovaszNumerator k)) :
    StoresInt (wordEnd state) (workSlot 257) (lovaszNumerator k) := by
  refine ⟨wordNegative (state.getReg .x11), wordDigits (wordMagnitude (state.getReg .x11)), ?_, ?_⟩
  · have stored := wordEnd_stores state pc
    rwa [slot] at stored
  · rw [wordEnd_value, value]
    have small := lovaszNumerator_le k
    generalize lovaszNumerator k = p at small ⊢
    interval_cases p <;> rfl

/-- The complete `d_k² · p_k` product, from instruction 329 back to the comparison. -/
theorem run_timesNumerator (state : State) (k : Nat) (square : Int) (squareBits : Nat)
    (positive : 0 < k) (bound : k < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 329))
    (control : Control state k)
    (squareStored : StoresInt state (workSlot 256) square)
    (squareBound : square.natAbs ≤ 2 ^ squareBits) (capacity : squareBits / 32 + 1 + 1 ≤ 256) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ ProgramMul.multiplicationCallBudget (squareBits / 32 + 1) (7 / 32 + 1) + 40 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 333) ∧
      StoresInt finish (workSlot 259) (square * lovaszNumerator k) ∧
      WorkEffect state finish [257, 259] := by
  let s1 := numeratorSetup state
  have f1 := numeratorSetup_fields state k pc control.index positive bound
  have e1 : WorkEffect state s1 [] := by
    apply WorkEffect.of_memory _ f1.2.2.2.2.1
    intro reg saved
    apply f1.2.2.2.2.2 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have safe : SlotSafe (s1.getReg .x10) := by rw [f1.2.2.1]; exact workSlot_safe 257 (by decide)
  obtain ⟨t2, run2, bound2⟩ := run_word s1 f1.1 safe
  let s2 := wordEnd s1
  have e2 := numeratorWord_effect s1 f1.1 f1.2.2.1
  have stored2 := numeratorWord_stores s1 k f1.1 f1.2.2.1 f1.2.2.2.1
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1327) := by
    rw [(wordEnd_fields s1 f1.1).1, f1.2.1]; rfl
  let s3 := numeratorTail s2
  have f3 := numeratorTail_fields s2 pc2
  have e3 : WorkEffect s2 s3 [] := by
    apply WorkEffect.of_memory _ f3.2.2.2.2.2.1
    intro reg saved
    apply f3.2.2.2.2.2.2 reg <;> rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst h <;> decide
  have e123 := (e1.trans e2).trans e3
  have square3 : StoresInt s3 (workSlot 256) square :=
    e123.frame 256 (by decide) (by simp) squareStored
  have numerator3 : StoresInt s3 (workSlot 257) (lovaszNumerator k) :=
    e3.frame 257 (by decide) (by simp) stored2
  have control3 := control.after e123.main
  obtain ⟨finish, t4, c4, run4, budget4, result4⟩ :=
    run_workMul s3 259 256 257 square (lovaszNumerator k) squareBits 7 f3.1 f3.2.2.1 f3.2.2.2.1
      f3.2.2.2.2.1 square3 numerator3 (by decide) (by decide) (by decide) (by decide) (by decide)
      squareBound (by have := lovaszNumerator_le k; simp; omega) capacity control3.stack
  refine ⟨finish, 12 + t2 + 5 + t4, 12 + t2 + 5 + c4,
    ((run_numeratorSetup state pc).thenDo run2 |>.thenDo (run_numeratorTail s2 pc2)).thenDo run4,
    by omega, ?_, result4.stored, ?_⟩
  · rw [result4.pc, f3.2.1]; rfl
  · simpa using e123.trans result4.effect

end HermiteSVP.RiscvCandidate.MainLovasz
