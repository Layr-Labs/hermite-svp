import RiscvCandidate.MainLovaszBlocks
import RiscvCandidate.AxpyRunBase

/-!
Determinant-square cache fill (image words 4722..4733).

The entry conversion (`ShadowIn`) jumps here before the first LLL iteration. For every
index `j < n` the loop squares the leading determinant `d_j` (work slot `192+j`) into the
cache slot `210+j` with one multiplication call, then the block jumps to the loop head at 172.
The Lovász test reads `d_k²` from this cache, and every swap re-squares the new pivot.

    4722  addi x24, x0, 0
    4723  slli x10, x24, 12 ; lui x15, 466 ; add x10, x10, x15     x10 = slot 210+j
    4726  slli x11, x24, 12 ; lui x15, 448 ; add x11, x11, x15     x11 = slot 192+j
    4729  addi x12, x11, 0 ; jal x1, mul                           slot 210+j := d_j·d_j
    4731  addi x24, x24, 1 ; bne x24, x18, 4723
    4733  jal x0, 172
-/
namespace HermiteSVP.RiscvCandidate.SquareInit

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Cycles of one loop iteration at index `j`. -/
def squareStepBudget (j : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget ((35*j)/32+1) ((35*j)/32+1) + 10

/-- Cycles of the whole fill for `count` indices: the entry `addi`, the iterations and the exit jump. -/
def squareInitBudget : Nat → Nat
  | 0 => 2
  | m + 1 => squareInitBudget m + squareStepBudget m

theorem squareInitBudget_le {n : Nat} (nle : n ≤ 8) : squareInitBudget n ≤ squareInitBudget 8 := by
  interval_cases n <;> decide

/-! ### Entry -/

theorem run_entry (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4722)) :
    Runs Program.image state (execInstrBr state (.ADDI .x24 .x0 0)) 1 1 := by
  apply run_path [.ADDI .x24 .x0 0] [4722] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem entry_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4722)) :
    (execInstrBr state (.ADDI .x24 .x0 0)).pc = BitVec.ofNat 64 (4096 + 4 * 4723) ∧
    (execInstrBr state (.ADDI .x24 .x0 0)).getReg .x24 = 0#64 ∧
    (∀ address, (execInstrBr state (.ADDI .x24 .x0 0)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x24 → (execInstrBr state (.ADDI .x24 .x0 0)).getReg reg = state.getReg reg) := by
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · simp [execInstrBr, pc_set, reg_pc, pc]
  · simp [execInstrBr, reg_pc, reg_set, reg_zero]; decide
  · intro reg h; simp [execInstrBr, reg_set, h]; rintro rfl; simp [reg_zero]

/-! ### Call setup (4723..4730) -/

def callInstructions : List Instr :=
  [.SLLI .x10 .x24 12, .LUI .x15 466, .ADD .x10 .x10 .x15, .SLLI .x11 .x24 12,
   .LUI .x15 448, .ADD .x11 .x11 .x15, .ADDI .x12 .x11 0, .JAL .x1 2081060]
def callEnd (state : State) : State := callInstructions.foldl execInstrBr state
def callPre (state : State) : State := (callInstructions.take 7).foldl execInstrBr state
theorem callEnd_eq (state : State) : callEnd state = execInstrBr (callPre state) (.JAL .x1 2081060) := rfl
theorem jalLink_reg (s : State) (off : BitVec 21) (r : Reg) (h : r ≠ .x1) :
    (execInstrBr s (.JAL .x1 off)).getReg r = s.getReg r := by
  cases r <;> simp_all [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]

theorem run_call (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4723)) :
    Runs Program.image state (callEnd state) 8 8 := by
  apply run_path callInstructions [4723, 4724, 4725, 4726, 4727, 4728, 4729, 4730] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [callInstructions, execInstrBr, reg_pc, reg_set, pc_set, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem call_fields (state : State) (j : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4723))
    (r24 : state.getReg .x24 = BitVec.ofNat 64 j) :
    (callEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 707) ∧
    (callEnd state).getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 4731) ∧
    (callEnd state).getReg .x10 = workSlot (210+j) ∧
    (callEnd state).getReg .x11 = workSlot (192+j) ∧
    (callEnd state).getReg .x12 = workSlot (192+j) ∧
    (∀ address, (callEnd state).getMem address = state.getMem address) ∧
    MainPreserved state (callEnd state) := by
  have e0 : signExtend12 0#12 = 0#64 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · simp [callEnd, callInstructions, execInstrBr, reg_pc, reg_set, pc_set, pc, signExtend21]
  · simp [callEnd, callInstructions, execInstrBr, reg_pc, reg_set, pc_set, pc]
  · simp [callEnd, callInstructions, execInstrBr, reg_pc, reg_set, r24, MainLovasz.cache_calc]
  · simp [callEnd, callInstructions, execInstrBr, reg_pc, reg_set, r24, MainLovasz.determinant_calc]
  · simp [callEnd, callInstructions, execInstrBr, reg_pc, reg_set, r24, MainLovasz.determinant_calc, e0]
  · intro reg saved
    have hne : reg ≠ .x1 := by
      rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;> decide
    rw [callEnd_eq, jalLink_reg _ _ _ hne]
    rcases saved with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst reg <;>
      simp only [callPre, callInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr,
        reg_pc, reg_set, reduceCtorEq, ↓reduceIte]

/-! ### Loop tail (4731..4733) -/

theorem run_increment (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4731)) :
    Runs Program.image state (execInstrBr state (.ADDI .x24 .x24 1)) 1 1 := by
  apply run_path [.ADDI .x24 .x24 1] [4731] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem increment_fields (state : State) (j : Nat) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4731))
    (r24 : state.getReg .x24 = BitVec.ofNat 64 j) :
    (execInstrBr state (.ADDI .x24 .x24 1)).pc = BitVec.ofNat 64 (4096 + 4 * 4732) ∧
    (execInstrBr state (.ADDI .x24 .x24 1)).getReg .x24 = BitVec.ofNat 64 (j+1) ∧
    (∀ address, (execInstrBr state (.ADDI .x24 .x24 1)).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x24 → (execInstrBr state (.ADDI .x24 .x24 1)).getReg reg = state.getReg reg) := by
  refine ⟨?_, ?_, fun _ => rfl, ?_⟩
  · simp [execInstrBr, pc_set, reg_pc, pc]
  · have e1 : signExtend12 (1 : BitVec 12) = (1 : BitVec 64) := by decide
    simp only [execInstrBr, reg_set, r24, reduceCtorEq, ↓reduceIte, reg_pc]
    rw [e1]
    first
      | exact (BitVec.ofNat_add j 1).symm
      | simp [BitVec.ofNat_add]
      | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod])
  · intro reg h; simp [execInstrBr, reg_set, h]; rintro rfl; simp [reg_zero]

theorem run_exit (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4733)) :
    Runs Program.image state (execInstrBr state (.JAL .x0 2078908)) 1 1 :=
  Axpy.run_jalZ state 4733 _ pc (by decide) rfl

theorem exit_pc (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4733)) :
    (execInstrBr state (.JAL .x0 2078908)).pc = BitVec.ofNat 64 (4096 + 4 * 172) := by
  simp [execInstrBr, pc_set, pc, signExtend21]

/-! ### One iteration -/

theorem ofNat_ne (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

theorem run_step (state : State) (n j : Nat) (d : Int) (inside : j < n) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4723))
    (r24 : state.getReg .x24 = BitVec.ofNat 64 j) (r18 : state.getReg .x18 = BitVec.ofNat 64 n)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (det : StoresInt state (workSlot (192+j)) d) (bound : d.natAbs ≤ 2^(35*j)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ squareStepBudget j ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * (if j + 1 < n then 4723 else 4733)) ∧
      finish.getReg .x24 = BitVec.ofNat 64 (j+1) ∧
      StoresInt finish (workSlot (210+j)) (d*d) ∧
      (∀ index, index < 288 → index ≠ 210+j → SlotMemoryEq state finish (workSlot index)) ∧
      (∀ reg, MainRegister reg → reg ≠ .x24 → finish.getReg reg = state.getReg reg) := by
  obtain ⟨cpc, c1, c10, c11, c12, cmem, cmain⟩ := call_fields state j pc r24
  have callEffect : WorkEffect state (callEnd state) [] := WorkEffect.of_memory cmain cmem
  obtain ⟨s2, t2, c2, run2, budget2, result2⟩ :=
    run_workMul (callEnd state) (210+j) (192+j) (192+j) d d (35*j) (35*j) cpc c10 c11 c12
      (callEffect.frame _ (by omega) (by simp) det) (callEffect.frame _ (by omega) (by simp) det)
      (by omega) (by omega) (by omega) (by omega) (by omega) bound bound (by omega)
      ((cmain .x2 (by simp [MainRegister])).trans sp)
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4731) := by
    rw [result2.pc, c1]; rfl
  have effect2 := callEffect.trans result2.effect
  have r24' : s2.getReg .x24 = BitVec.ofNat 64 j :=
    (effect2.main .x24 (by simp [MainRegister])).trans r24
  have r18' : s2.getReg .x18 = BitVec.ofNat 64 n :=
    (effect2.main .x18 (by simp [MainRegister])).trans r18
  obtain ⟨ipc, i24, imem, iregs⟩ := increment_fields s2 j pc2 r24'
  have run3 := run_increment s2 pc2
  set s3 := execInstrBr s2 (.ADDI .x24 .x24 1)
  have r18'' : s3.getReg .x18 = BitVec.ofNat 64 n := (iregs .x18 (by decide)).trans r18'
  have stored3 : StoresInt s3 (workSlot (210+j)) (d*d) := result2.stored.frame (fun _ _ => imem _)
  have memory3 : ∀ index, index < 288 → index ≠ 210+j → SlotMemoryEq state s3 (workSlot index) := by
    intro index hi ne
    exact (effect2.memory index hi (by simp; omega)).trans (fun _ _ => imem _)
  have regs3 : ∀ reg, MainRegister reg → reg ≠ .x24 → s3.getReg reg = state.getReg reg := by
    intro reg main ne
    rw [iregs reg ne]; exact effect2.main reg main
  change c2 ≤ ProgramMul.multiplicationCallBudget ((35*j)/32+1) ((35*j)/32+1) at budget2
  by_cases more : j + 1 < n
  · have different : s3.getReg .x24 ≠ s3.getReg .x18 := by
      rw [i24, r18'']; exact ofNat_ne _ _ (by omega) (by omega) (by omega)
    have run4 := ExactDiv.run_bne_taken s3 4732 .x24 .x18 (BitVec.ofInt 13 (-36)) ipc (by decide) rfl different
    refine ⟨_, _, _, (((run_call state pc).thenDo run2).thenDo run3).thenDo run4,
      by unfold squareStepBudget; omega, ?_, by rw [reg_pc, i24],
      stored3.frame (fun _ _ => mem_pc _ _ _), fun index hi ne => (memory3 index hi ne).trans (fun _ _ => mem_pc _ _ _),
      fun reg main ne => by rw [reg_pc, regs3 reg main ne]⟩
    rw [if_pos more, pc_set, ipc]; decide
  · have same : s3.getReg .x24 = s3.getReg .x18 := by
      rw [i24, r18'', show j + 1 = n by omega]
    have run4 := ExactDiv.run_bne_fall s3 4732 .x24 .x18 (BitVec.ofInt 13 (-36)) ipc (by decide) rfl same
    refine ⟨_, _, _, (((run_call state pc).thenDo run2).thenDo run3).thenDo run4,
      by unfold squareStepBudget; omega, ?_, by rw [reg_pc, i24],
      stored3.frame (fun _ _ => mem_pc _ _ _), fun index hi ne => (memory3 index hi ne).trans (fun _ _ => mem_pc _ _ _),
      fun reg main ne => by rw [reg_pc, regs3 reg main ne]⟩
    rw [if_neg more, pc_set]

/-! ### The loop -/

theorem run_loop (n : Nat) (d : Nat → Int) (nle : n ≤ 8)
    (bounds : ∀ i, i < n → (d i).natAbs ≤ 2^(35*i)) :
    ∀ (count j : Nat) (state : State), j + count = n → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 4723) →
      state.getReg .x24 = BitVec.ofNat 64 j → state.getReg .x18 = BitVec.ofNat 64 n →
      state.getReg .x2 = BitVec.ofNat 64 Program.stackTop →
      (∀ i, j ≤ i → i < n → StoresInt state (workSlot (192+i)) (d i)) →
      ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
        cycles + squareInitBudget j ≤ squareInitBudget n ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 4733) ∧
        (∀ i, j ≤ i → i < n → StoresInt finish (workSlot (210+i)) (d i * d i)) ∧
        (∀ index, index < 288 → (index < 210+j ∨ 210+n ≤ index) →
          SlotMemoryEq state finish (workSlot index)) ∧
        (∀ reg, MainRegister reg → reg ≠ .x24 → finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro j state h0 h; omega
  | succ count ih =>
    intro j state total _ pc r24 r18 sp dets
    obtain ⟨s1, t1, c1, run1, cost1, pc1, x24, sq1, mem1, regs1⟩ :=
      run_step state n j (d j) (by omega) nle pc r24 r18 sp (dets j le_rfl (by omega)) (bounds j (by omega))
    by_cases more : j + 1 < n
    · rw [if_pos more] at pc1
      obtain ⟨fin, t2, c2, run2, cost2, pc2, sq2, mem2, regs2⟩ :=
        ih (j+1) s1 (by omega) (by omega) pc1 x24
          ((regs1 .x18 (by simp [MainRegister]) (by decide)).trans r18)
          ((regs1 .x2 (by simp [MainRegister]) (by decide)).trans sp)
          (fun i lo hi => (dets i (by omega) hi).frame (mem1 _ (by omega) (by omega)))
      refine ⟨fin, _, _, run1.thenDo run2, ?_, pc2, ?_, ?_, ?_⟩
      · have : squareInitBudget (j+1) = squareInitBudget j + squareStepBudget j := rfl
        omega
      · intro i lo hi
        by_cases e : i = j
        · subst e; exact sq1.frame (mem2 _ (by omega) (Or.inl (by omega)))
        · exact sq2 i (by omega) hi
      · intro index hi side
        exact (mem1 index hi (by omega)).trans (mem2 index hi (by omega))
      · intro reg main ne; rw [regs2 reg main ne, regs1 reg main ne]
    · rw [if_neg more] at pc1
      have last : j + 1 = n := by omega
      refine ⟨s1, t1, c1, run1, ?_, pc1, ?_, fun index hi side => mem1 index hi (by omega), regs1⟩
      · have : squareInitBudget (j+1) = squareInitBudget j + squareStepBudget j := rfl
        rw [← last]; omega
      · intro i lo hi
        have e : i = j := by omega
        subst e; exact sq1

/-! ### The whole fill -/

theorem run_squareInit (state : State) (n : Nat) (d : Nat → Int) (positive : 0 < n) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4722))
    (r18 : state.getReg .x18 = BitVec.ofNat 64 n)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (dets : ∀ i, i < n → StoresInt state (workSlot (192+i)) (d i))
    (bounds : ∀ i, i < n → (d i).natAbs ≤ 2^(35*i)) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ squareInitBudget n ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 172) ∧
      (∀ i, i < n → StoresInt finish (workSlot (210+i)) (d i * d i)) ∧
      (∀ index, index < 288 → (index < 210 ∨ 218 ≤ index) → SlotMemoryEq state finish (workSlot index)) ∧
      (∀ reg, MainRegister reg → reg ≠ .x24 → finish.getReg reg = state.getReg reg) := by
  obtain ⟨epc, e24, emem, eregs⟩ := entry_fields state pc
  have run0 := run_entry state pc
  set s0 := execInstrBr state (.ADDI .x24 .x0 0)
  obtain ⟨s1, t1, c1, run1, cost1, pc1, sq1, mem1, regs1⟩ :=
    run_loop n d nle bounds n 0 s0 (by omega) positive epc e24
      ((eregs .x18 (by decide)).trans r18) ((eregs .x2 (by decide)).trans sp)
      (fun i _ hi => (dets i hi).frame (fun _ _ => emem _))
  have run2 := run_exit s1 pc1
  refine ⟨_, _, _, (run0.thenDo run1).thenDo run2, ?_, exit_pc s1 pc1, ?_, ?_, ?_⟩
  · have : squareInitBudget 0 = 2 := rfl
    omega
  · intro i hi
    exact (sq1 i (by omega) hi).frame (fun _ _ => Axpy.jalZ_mem _ _ _)
  · intro index hi side off ho
    rw [Axpy.jalZ_mem]
    exact (mem1 index hi (by omega) off ho).trans (emem _)
  · intro reg main ne
    rw [Axpy.jalZ_regs, regs1 reg main ne, eregs reg ne]

end HermiteSVP.RiscvCandidate.SquareInit
