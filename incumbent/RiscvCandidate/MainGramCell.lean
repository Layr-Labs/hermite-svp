import RiscvCandidate.MainGramStore

/-! Complete execution of a single initial Gram-matrix entry. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramCellStart (state : State) : State :=
  execInstrBr (execInstrBr state (.ADDI .x21 .x0 0)) (.ADDI .x22 .x0 0)
def gramBeforeStore (state : State) (n : Nat) : State := gramDotLoopEnd (gramCellStart state) n
def gramCellEnd (state : State) (n : Nat) : State := gramStoreEnd (gramBeforeStore state n)

theorem run_gramCellStart (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 43)) :
    Runs Program.image state (gramCellStart state) 2 2 := by
  apply run_path [.ADDI .x21 .x0 0, .ADDI .x22 .x0 0] [43,44] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [execInstrBr, MachineState.setPC, pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem gramCellStart_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 43)) :
    (gramCellStart state).pc = BitVec.ofNat 64 (4096 + 4 * 45) ∧
    (gramCellStart state).getReg .x21 = 0#64 ∧ (gramCellStart state).getReg .x22 = 0#64 ∧
    (∀ address, (gramCellStart state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x21 → reg ≠ .x22 → (gramCellStart state).getReg reg = state.getReg reg) := by
  simp only [gramCellStart, execInstrBr, MachineState.setPC, MachineState.getReg,
    MachineState.setReg, MachineState.getMem, signExtend12, pc, reduceCtorEq, ↓reduceIte]
  refine ⟨by decide, rfl, rfl, (by intro address; trivial), ?_⟩
  intro reg h21 h22
  cases reg <;> simp_all

theorem gramBeforeStore_result {n : Nat} (state : State) (basis : Basis n) (row col : Fin n)
    (hn : 0 < n) (dimensionBound : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 43))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row.val)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col.val)
    (initialWords : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i)) :
    ∃ steps cycles, Runs Program.image state (gramBeforeStore state n) steps cycles ∧
      cycles ≤ 25 * n + 2 ∧
      (gramBeforeStore state n).pc = BitVec.ofNat 64 (4096 + 4 * 67) ∧
      (gramBeforeStore state n).getReg .x22 = BitVec.ofInt 64 (gramPartial basis row col n) ∧
      GramDotPreserved state (gramBeforeStore state n) ∧
      ∀ address, (gramBeforeStore state n).getMem address = state.getMem address := by
  have start := gramCellStart_fields state pc
  have dim := (start.2.2.2.2 .x18 (by decide) (by decide)).trans dimension
  have row' := (start.2.2.2.2 .x19 (by decide) (by decide)).trans rowReg
  have col' := (start.2.2.2.2 .x20 (by decide) (by decide)).trans colReg
  have words : ∀ i j : Fin n,
      InitialWordStored (gramCellStart state) (basisSlot i.val j.val) (basis j i) := by
    intro i j
    exact (initialWords i j).frame (fun offset inside => start.2.2.2.1 _)
  obtain ⟨steps, cycles, loopRun, budget, invariant⟩ :=
    run_gramDotPrefix (gramCellStart state) basis row col n hn dimensionBound (Nat.le_refl n)
      start.1 dim row' col' start.2.1 start.2.2.1 words
  refine ⟨2 + steps, 2 + cycles, (run_gramCellStart state pc).thenDo loopRun, by omega,
    ?_, invariant.2.2.1, ?_, ?_⟩
  · simpa [gramBeforeStore] using invariant.1
  · intro reg h5 h6 h7 h8 h15 h21 h22
    exact (invariant.2.2.2.1 reg h5 h6 h7 h8 h15 h21 h22).trans (start.2.2.2.2 reg h21 h22)
  · intro address
    exact (invariant.2.2.2.2 address).trans (start.2.2.2.1 address)

def GramCellPreserved (start finish : State) : Prop :=
  ∀ reg ∈ [.x2, .x18, .x19, .x20], finish.getReg reg = start.getReg reg

theorem run_gramCell {n : Nat} (state : State) (basis : Basis n) (row col : Fin n)
    (hn : 0 < n) (dimensionBound : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 43))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (rowReg : state.getReg .x19 = BitVec.ofNat 64 row.val)
    (colReg : state.getReg .x20 = BitVec.ofNat 64 col.val)
    (initialWords : ∀ i j : Fin n, InitialWordStored state (basisSlot i.val j.val) (basis j i))
    (fits : EntriesFit riscvEntryBits basis) :
    ∃ steps cycles, Runs Program.image state (gramCellEnd state n) steps cycles ∧ cycles ≤ 227 ∧
      (gramCellEnd state n).pc = BitVec.ofNat 64 (4096 + 4 * 74) ∧
      StoresInt (gramCellEnd state n) (gramSlot row.val col.val) (gramPartial basis row col n) ∧
      GramCellPreserved state (gramCellEnd state n) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress (gramSlot row.val col.val) offset) →
        (gramCellEnd state n).getMem address = state.getMem address) := by
  obtain ⟨steps, cycles, beforeRun, budget, beforePC, sum, registers, memory⟩ :=
    gramBeforeStore_result state basis row col hn dimensionBound pc dimension rowReg colReg initialWords
  have row' := (registers .x19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans rowReg
  have col' := (registers .x20 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans colReg
  obtain ⟨storeSteps, storeRun, storeBudget⟩ := run_gramStore (gramBeforeStore state n)
    row.val col.val beforePC row' col' (by have h := row.isLt; omega) (by have h := col.isLt; omega)
  have valueBound : (gramPartial basis row col n).natAbs ≤ 2^35 :=
    (gramPartial_bound basis row col n fits).trans (by omega)
  refine ⟨steps + storeSteps, cycles + storeSteps, beforeRun.thenDo storeRun, by omega,
    gramStoreEnd_pc _ _ _ beforePC row' col',
    gramStoreEnd_value _ _ _ _ beforePC row' col' sum valueBound, ?_, ?_⟩
  · intro reg member
    have r1 : reg ≠ .x1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r5 : reg ≠ .x5 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r6 : reg ≠ .x6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r7 : reg ≠ .x7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r8 : reg ≠ .x8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r10 : reg ≠ .x10 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r11 : reg ≠ .x11 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r15 : reg ≠ .x15 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r21 : reg ≠ .x21 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    have r22 : reg ≠ .x22 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; rcases member with rfl | rfl | rfl | rfl <;> decide
    exact (gramStoreEnd_registers _ _ _ beforePC row' col' reg r1 r5 r6 r7 r10 r11 r15).trans
      (registers reg r5 r6 r7 r8 r15 r21 r22)
  · intro address outside
    apply Eq.trans _ (memory address)
    apply gramStoreEnd_memory _ _ _ beforePC row' col' address
    · simpa [wordAddress] using outside 0 (by decide)
    · exact outside 8 (by decide)
    · exact outside 16 (by decide)
    · exact outside 24 (by decide)

attribute [irreducible] gramCellStart gramBeforeStore gramCellEnd

end HermiteSVP.RiscvCandidate.MainExecution
