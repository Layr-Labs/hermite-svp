import RiscvCandidate.MainReduceEffect
import RiscvCandidate.MainLovaszControl
import RiscvCandidate.ProgramFast

/-! Exact outer-loop termination guard and fuel accounting. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
open MainOutput (reg_set reg_pc pc_set mem_pc reg_zero)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def outerTest (state : State) : State := execInstrBr state (.BGEU .x19 .x18 24)
theorem run_outerTest (state : State) (pc : state.pc = BitVec.ofNat 64 (4096+4*172)) :
    Runs Program.image state (outerTest state) 1 1 :=
  Runs.ordinary (fetch_fast Program.image state 172 (.base (.BGEU .x19 .x18 24))
    (by decide) pc (by rfl)) (by rfl)

theorem outerTest_fields (state : State) (n k : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*172))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (hn : n ≤ 8) (hk : k ≤ 8) :
    (outerTest state).pc = BitVec.ofNat 64 (4096+4*(if k<n then 173 else 178)) ∧
      WorkEffect state (outerTest state) [] := by
  have compare : (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 n) = decide (k<n) := by
    simp only [BitVec.ult,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^64),
      Nat.mod_eq_of_lt (by omega : n<2^64)]
  constructor
  · by_cases more : k<n <;>
      simp [outerTest,execInstrBr,rn,rk,compare,more,pc,pc_set,signExtend13]
  · apply WorkEffect.of_memory
    · intro reg main
      simp only [outerTest,execInstrBr,rn,rk,compare]
      split <;> rfl
    · intro address
      simp only [outerTest,execInstrBr,rn,rk,compare]
      split <;> rfl

def outerFuelInstructions : List Instr :=
  [.BEQ .x23 .x0 1364,.ADDI .x23 .x23 (-1),.JAL .x0 17048]
def outerFuelHead (state : State) : State :=
  [Instr.BEQ .x23 .x0 1364,.ADDI .x23 .x23 (-1)].foldl execInstrBr state
def outerFuelEnd (state : State) : State := outerFuelInstructions.foldl execInstrBr state
theorem outerFuelEnd_split (state : State) :
    outerFuelEnd state = execInstrBr (outerFuelHead state) (.JAL .x0 17048) := rfl

theorem run_outerFuelHead (state : State) (fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*173))
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    Runs Program.image state (outerFuelHead state) 2 2 := by
  have nonzero : BitVec.ofNat 64 fuel ≠ 0#64 := by
    intro equality
    have value := congrArg BitVec.toNat equality
    change fuel % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt (by omega)] at value
    omega
  have raw : state.regs .x23 = BitVec.ofNat 64 fuel := counter
  apply run_path [Instr.BEQ .x23 .x0 1364,.ADDI .x23 .x23 (-1)] [173,174] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [execInstrBr,MachineState.getReg,MachineState.setPC,pc,raw,nonzero]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

theorem outerFuelHead_fields (state : State) (fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*173))
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    (outerFuelHead state).pc = BitVec.ofNat 64 (4096+4*175) ∧
    (outerFuelHead state).getReg .x23 = BitVec.ofNat 64 (fuel-1) ∧
    (∀ reg, reg ≠ .x23 → (outerFuelHead state).getReg reg = state.getReg reg) ∧
    (∀ address, (outerFuelHead state).getMem address = state.getMem address) := by
  have nonzero : BitVec.ofNat 64 fuel ≠ 0#64 := by
    intro equality
    have value := congrArg BitVec.toNat equality
    change fuel % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt (by omega)] at value
    omega
  refine ⟨?_,?_,?_,?_⟩
  · simp [outerFuelHead,execInstrBr,pc_set,reg_pc,reg_zero,pc,counter,nonzero]
  · simp [outerFuelHead,execInstrBr,reg_pc,reg_set,reg_zero,
      counter,nonzero,MainLovasz.decrement_word fuel positive]
    exact MainLovasz.decrement_word fuel positive
  · intro reg n23
    simp only [outerFuelHead,List.foldl_cons,List.foldl_nil,
      execInstrBr,reg_pc,reg_set,reg_zero,counter,beq_iff_eq,nonzero,↓reduceIte]
    cases reg <;> simp_all [reg_zero]
  · intro address
    simp [outerFuelHead,execInstrBr,reg_pc,reg_set,reg_zero,
      mem_pc,MachineState.getMem_setReg,counter,nonzero]

theorem run_outerFuel (state : State) (fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*173))
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    Runs Program.image state (outerFuelEnd state) 3 3 := by
  have head := outerFuelHead_fields state fuel pc counter positive cap
  rw [outerFuelEnd_split]
  exact (run_outerFuelHead state fuel pc counter positive cap).thenDo
    (AddSubWide.run_jal _ 175 17048 head.1 (by decide) rfl)

theorem outerFuelEnd_fields (state : State) (k fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*173))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (kpos : 0 < k) (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    (outerFuelEnd state).pc = BitVec.ofNat 64 (4096+4*4437) ∧
    (outerFuelEnd state).getReg .x23 = BitVec.ofNat 64 (fuel-1) ∧
    LoopEffect state (outerFuelEnd state) [.x20,.x23] [] := by
  have head := outerFuelHead_fields state fuel pc counter positive cap
  rw [outerFuelEnd_split]
  refine ⟨?_,?_,?_,?_⟩
  · rw [AddSubWide.jal_pc, head.1]; decide
  · rw [AddSubWide.jal_regs]; exact head.2.1
  · intro reg main outside
    have apart : reg ≠ .x20 ∧ reg ≠ .x23 := by simpa using outside
    rw [AddSubWide.jal_regs]; exact head.2.2.1 reg apart.2
  · intro index _ _ offset _
    rw [AddSubWide.jal_mem]; exact head.2.2.2 _

def outerSkipInstructions : List Instr :=
  [.BEQ .x23 .x0 1340,.ADDI .x23 .x23 (-1),.JAL .x0 440]
def outerSkipEnd (state : State) : State := outerSkipInstructions.foldl execInstrBr state

theorem run_outerSkip (state : State) (fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*179))
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    Runs Program.image state (outerSkipEnd state) 3 3 := by
  have nonzero : BitVec.ofNat 64 fuel ≠ 0#64 := by
    intro equality
    have value := congrArg BitVec.toNat equality
    change fuel % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt (by omega)] at value
    omega
  have raw : state.regs .x23 = BitVec.ofNat 64 fuel := counter
  apply run_path outerSkipInstructions [179,180,181] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [outerSkipInstructions,execInstrBr,MachineState.getReg,MachineState.setPC,pc,raw,nonzero]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def outerSkipCount (state : State) : State :=
  execInstrBr (execInstrBr state (.BEQ .x23 .x0 1340)) (.ADDI .x23 .x23 (-1))

theorem outerSkipEnd_eq (state : State) :
    outerSkipEnd state = execInstrBr (outerSkipCount state) (.JAL .x0 440) := rfl

theorem outerSkipCount_fields (state : State) (fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*179))
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    (outerSkipCount state).pc = BitVec.ofNat 64 (4096+4*181) ∧
    (outerSkipCount state).getReg .x23 = BitVec.ofNat 64 (fuel-1) ∧
    (∀ reg, reg ≠ .x23 → (outerSkipCount state).getReg reg = state.getReg reg) ∧
    (∀ address, (outerSkipCount state).getMem address = state.getMem address) := by
  have nonzero : BitVec.ofNat 64 fuel ≠ 0#64 := by
    intro equality
    have value := congrArg BitVec.toNat equality
    change fuel % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt (by omega)] at value
    omega
  refine ⟨?_,?_,?_,?_⟩
  · simp [outerSkipCount,execInstrBr,pc_set,reg_pc,reg_zero,pc,counter,nonzero]
  · simp [outerSkipCount,execInstrBr,reg_pc,reg_set,reg_zero,
      counter,nonzero,MainLovasz.decrement_word fuel positive]
    exact MainLovasz.decrement_word fuel positive
  · intro reg n23
    simp only [outerSkipCount,execInstrBr,reg_pc,reg_set,reg_zero,counter,beq_iff_eq,nonzero,↓reduceIte]
    cases reg <;> simp_all [reg_zero]
  · intro address
    simp [outerSkipCount,execInstrBr,reg_pc,reg_set,reg_zero,
      mem_pc,MachineState.getMem_setReg,counter,nonzero]

theorem outerSkipJump_fields (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*181)) :
    (execInstrBr state (.JAL .x0 440)).pc = BitVec.ofNat 64 (4096+4*291) ∧
    (∀ reg, (execInstrBr state (.JAL .x0 440)).getReg reg = state.getReg reg) ∧
    (∀ address, (execInstrBr state (.JAL .x0 440)).getMem address = state.getMem address) := by
  refine ⟨?_,?_,?_⟩
  · simp [execInstrBr,reg_pc,reg_set,pc_set,reg_zero,signExtend21,pc]
  · intro reg
    simp [execInstrBr,reg_pc,reg_set,pc_set,reg_zero]
    by_cases h : reg = .x0
    · subst h; simp [reg_zero]
    · simp [h]
  · intro address
    simp [execInstrBr,reg_pc,reg_set,pc_set,reg_zero,mem_pc,MachineState.getMem_setReg]

theorem outerSkipEnd_fields (state : State) (fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*179))
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (positive : 0 < fuel) (cap : fuel ≤ 28008) :
    (outerSkipEnd state).pc = BitVec.ofNat 64 (4096+4*291) ∧
    (outerSkipEnd state).getReg .x23 = BitVec.ofNat 64 (fuel-1) ∧
    LoopEffect state (outerSkipEnd state) [.x23] [] := by
  have count := outerSkipCount_fields state fuel pc counter positive cap
  have jump := outerSkipJump_fields (outerSkipCount state) count.1
  rw [outerSkipEnd_eq]
  refine ⟨jump.1,(jump.2.1 .x23).trans count.2.1,?_,?_⟩
  · intro reg main outside
    have apart : reg ≠ .x23 := by simpa using outside
    exact (jump.2.1 reg).trans (count.2.2.1 reg apart)
  · intro index _ _ offset _
    exact (jump.2.2 _).trans (count.2.2.2 _)

theorem run_outerContinue (state : State) (n k fuel : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*172))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (counter : state.getReg .x23 = BitVec.ofNat 64 fuel)
    (nle : n ≤ 8) (kpos : 0 < k) (more : k<n) (positive : 0<fuel) (cap : fuel≤28008) :
    Runs Program.image state (outerFuelEnd (outerTest state)) 4 4 ∧
      (outerFuelEnd (outerTest state)).pc = BitVec.ofNat 64 (4096+4*4437) ∧
      (outerFuelEnd (outerTest state)).getReg .x23 = BitVec.ofNat 64 (fuel-1) ∧
      LoopEffect state (outerFuelEnd (outerTest state)) [.x20,.x23] [] := by
  have test := outerTest_fields state n k pc rn rk nle (by omega)
  have nextPc : (outerTest state).pc = BitVec.ofNat 64 (4096+4*173) := by
    simpa only [more,ite_true] using test.1
  have nextK := (test.2.main .x19 (by simp [MainRegister])).trans rk
  have nextFuel := (test.2.main .x23 (by simp [MainRegister])).trans counter
  have fuelFields := outerFuelEnd_fields (outerTest state) k fuel nextPc nextK nextFuel kpos positive cap
  exact ⟨(run_outerTest state pc).thenDo (run_outerFuel _ fuel nextPc nextFuel positive cap),
    fuelFields.1,fuelFields.2.1,by simpa using test.2.loop.trans fuelFields.2.2⟩

theorem run_outerDone (state : State) (n : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*172))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (rk : state.getReg .x19 = BitVec.ofNat 64 n) (nle : n≤8) :
    Runs Program.image state (outerTest state) 1 1 ∧
      (outerTest state).pc = BitVec.ofNat 64 (4096+4*178) ∧ WorkEffect state (outerTest state) [] := by
  have fields := outerTest_fields state n n pc rn rk nle nle
  exact ⟨run_outerTest state pc,by simpa using fields.1,fields.2⟩

attribute [irreducible] outerTest outerFuelEnd outerSkipEnd
end HermiteSVP.RiscvCandidate.MainExecution
