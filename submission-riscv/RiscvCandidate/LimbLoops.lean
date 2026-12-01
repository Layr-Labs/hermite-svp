import RiscvCandidate.LimbRowBody
import RiscvCandidate.LimbCountedLoop

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 4096
set_option linter.unusedVariables false

attribute [local irreducible] limbRowBodyEnd limbRowBodyState

theorem limbRowIterate_pointers (count : Nat) (state : State) :
    (limbRowIterate count state).getReg .x12 =
      state.getReg .x12 + BitVec.ofNat 64 (8 * count) ∧
    (limbRowIterate count state).getReg .x14 =
      state.getReg .x14 + BitVec.ofNat 64 (8 * count) := by
  exact ⟨counted_loop_pointer limbRowBodyEnd limbRowIterate
    limbRowIterate_zero limbRowIterate_succ (fun s => s.getReg .x12) 8
    (fun s => (limbRowBodyEnd_registers s).2.2.1) count state,
    counted_loop_pointer limbRowBodyEnd limbRowIterate
    limbRowIterate_zero limbRowIterate_succ (fun s => s.getReg .x14) 8
    (fun s => (limbRowBodyEnd_registers s).2.2.2.1) count state⟩

/-- Every digit iteration executes with the real register counter, including
the branch taken on all but the last iteration. Array-access premises concern
the initial pointers and all cells to be read or written. -/
theorem run_limbRowIterate (image : Image) (state : State) (start count : Nat)
    (bounded : start + 16 < 2 ^ 40) (countBound : count < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64
      (4096 + 4 * (start + if count = 0 then 15 else 1)))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count)
    (code : ∀ i : Fin 16, image.code[start + i.val]? = limbRowCode[i.val]?)
    (source : ∀ i < count,
      accessValid (state.getReg .x12 + BitVec.ofNat 64 (8 * i)) 8 = true)
    (destination : ∀ i < count,
      accessValid (state.getReg .x14 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    Runs image state (limbRowIterate count state) (14 * count) (17 * count) ∧
      (limbRowIterate count state).pc = BitVec.ofNat 64 (4096 + 4 * (start + 15)) ∧
      (limbRowIterate count state).getReg .x12 =
        state.getReg .x12 + BitVec.ofNat 64 (8 * count) ∧
      (limbRowIterate count state).getReg .x14 =
        state.getReg .x14 + BitVec.ofNat 64 (8 * count) := by
  let ready (n : Nat) (s : State) : Prop :=
    n < 2 ^ 64 ∧
    s.pc = BitVec.ofNat 64 (4096 + 4 * (start + if n = 0 then 15 else 1)) ∧
    s.getReg .x15 = BitVec.ofNat 64 n ∧
    (∀ i < n, accessValid (s.getReg .x12 + BitVec.ofNat 64 (8 * i)) 8 = true) ∧
    (∀ i < n, accessValid (s.getReg .x14 + BitVec.ofNat 64 (8 * i)) 8 = true)
  have one (n : Nat) (s : State) (initial : ready (n + 1) s) :
      Runs image s (limbRowBodyEnd s) 14 17 ∧ ready n (limbRowBodyEnd s) := by
    obtain ⟨nBound, currentPc, currentCount, reads, writes⟩ := initial
    have bodyPc : s.pc = BitVec.ofNat 64 (4096 + 4 * (start + 1)) := by
      simpa using currentPc
    refine ⟨run_limbRowBody image s start bounded bodyPc code
      (by simpa using reads 0 (by omega))
      (by simpa using writes 0 (by omega)), ?_⟩
    refine ⟨by omega, ?_, limbRowBodyEnd_count s n currentCount, ?_, ?_⟩
    · rw [limbRowBodyEnd_pc s n (by omega) currentCount, bodyPc]
      split
      · change BitVec.ofNat 64 _ + BitVec.ofNat 64 56 = _
        rw [← BitVec.ofNat_add]
        congr 1
      · rfl
    · intro i hi
      rw [(limbRowBodyEnd_registers s).2.2.1, limb_pointer_succ]
      exact reads (i + 1) (by omega)
    · intro i hi
      rw [(limbRowBodyEnd_registers s).2.2.2.1, limb_pointer_succ]
      exact writes (i + 1) (by omega)
  have result := runs_counted_loop image limbRowBodyEnd limbRowIterate
    limbRowIterate_zero limbRowIterate_succ 14 17 ready one count state
    ⟨countBound, pc, counter, source, destination⟩
  exact ⟨result.1, by simpa [ready] using result.2.2.1,
    (limbRowIterate_pointers count state).1, (limbRowIterate_pointers count state).2⟩

def limbRowEntry (state : State) : State := execInstrBr state (.BEQ .x15 .x0 60)
def limbRowExit (state : State) : State := execInstrBr state (.SD .x14 .x9 0)
def limbRowEnd (count : Nat) (state : State) : State :=
  limbRowExit (limbRowIterate count (limbRowEntry state))

theorem limbRowEntry_register (state : State) (reg : Reg) :
    (limbRowEntry state).getReg reg = state.getReg reg := by
  change (if state.getReg .x15 == state.getReg .x0 then
    state.setPC (state.pc + signExtend13 60) else state.setPC (state.pc + 4)).getReg reg = _
  rw [apply_ite (fun s : State => s.getReg reg)]
  simp only [MachineState.getReg_setPC, ite_self]

theorem limbRowEntry_memory (state : State) :
    (limbRowEntry state).mem = state.mem := by
  change (if state.getReg .x15 == state.getReg .x0 then
    state.setPC (state.pc + signExtend13 60) else state.setPC (state.pc + 4)).mem = _
  rw [apply_ite MachineState.mem]
  simp only [MachineState.setPC, ite_self]

theorem limbRowEntry_pc (state : State) :
    (limbRowEntry state).pc =
      if state.getReg .x15 = 0#64 then state.pc + 60 else state.pc + 4 := by
  by_cases zero : state.regs .x15 = 0#64 <;>
    simp [limbRowEntry, execInstrBr, MachineState.getReg,
      MachineState.setPC, signExtend13, zero]

theorem limbRowEntry_pc_count (state : State) (start count : Nat)
    (countBound : count < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * start))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count) :
    (limbRowEntry state).pc = BitVec.ofNat 64
      (4096 + 4 * (start + if count = 0 then 15 else 1)) := by
  simp only [limbRowEntry_pc, counter, word_count_zero count countBound, pc]
  split
  · change BitVec.ofNat 64 _ + BitVec.ofNat 64 60 = _
    rw [← BitVec.ofNat_add]
    congr 1
  · change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]
    congr 1

theorem limbRowIterate_pc (count : Nat) (state : State) (start : Nat)
    (countBound : count < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64
      (4096 + 4 * (start + if count = 0 then 15 else 1)))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count) :
    (limbRowIterate count state).pc = BitVec.ofNat 64 (4096 + 4 * (start + 15)) := by
  induction count generalizing state with
  | zero => simpa only [limbRowIterate_zero, ite_true] using pc
  | succ count ih =>
    rw [limbRowIterate_succ]
    apply ih (limbRowBodyEnd state) (by omega) ?_ (limbRowBodyEnd_count state count counter)
    rw [limbRowBodyEnd_pc state count (by omega) counter]
    have bodyPc : state.pc = BitVec.ofNat 64 (4096 + 4 * (start + 1)) := by
      simpa using pc
    rw [bodyPc]
    split
    · change BitVec.ofNat 64 _ + BitVec.ofNat 64 56 = _
      rw [← BitVec.ofNat_add]
      congr 1
    · rfl

theorem limbRowExit_register (state : State) (reg : Reg) :
    (limbRowExit state).getReg reg = state.getReg reg := by
  simp [limbRowExit, execInstrBr, MachineState.getReg, MachineState.setMem,
    MachineState.setPC]

theorem limbRowExit_pc (state : State) : (limbRowExit state).pc = state.pc + 4 := rfl

theorem limbRowEnd_pc (count : Nat) (state : State) (start : Nat)
    (countBound : count < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * start))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count) :
    (limbRowEnd count state).pc = BitVec.ofNat 64 (4096 + 4 * (start + 16)) := by
  rw [limbRowEnd, limbRowExit_pc, limbRowIterate_pc count (limbRowEntry state) start
    countBound (limbRowEntry_pc_count state start count countBound pc counter)
    ((limbRowEntry_register state .x15).trans counter)]
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem limbRowEnd_pointers (count : Nat) (state : State) :
    (limbRowEnd count state).getReg .x12 =
      state.getReg .x12 + BitVec.ofNat 64 (8 * count) ∧
    (limbRowEnd count state).getReg .x14 =
      state.getReg .x14 + BitVec.ofNat 64 (8 * count) := by
  simp only [limbRowEnd, limbRowExit_register,
    (limbRowIterate_pointers count (limbRowEntry state)).1,
    (limbRowIterate_pointers count (limbRowEntry state)).2, limbRowEntry_register]
  exact ⟨True.intro, True.intro⟩

/-- Exact execution of the entire scalar multiply-add routine, for any array
length fitting its 64-bit counter. The destination reserves one extra cell
for the final carry. The routine falls through to the next instruction. -/
theorem run_limbRow (image : Image) (state : State) (start count : Nat)
    (bounded : start + 16 < 2 ^ 40) (countBound : count < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * start))
    (counter : state.getReg .x15 = BitVec.ofNat 64 count)
    (code : ∀ i : Fin 16, image.code[start + i.val]? = limbRowCode[i.val]?)
    (source : ∀ i < count,
      accessValid (state.getReg .x12 + BitVec.ofNat 64 (8 * i)) 8 = true)
    (destination : ∀ i < count + 1,
      accessValid (state.getReg .x14 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    Runs image state (limbRowEnd count state) (14 * count + 2) (17 * count + 2) := by
  have rows (i : Fin 16) :
      (image.code[start + i.val]?).bind decodeInstruction =
        (limbRowInstructions[i.val]?).map Instruction.base := by
    rw [code i, limbRowCode_decodes]
  have entryFetch := fetch_of_code image state start (.base (.BEQ .x15 .x0 60))
    (by omega) pc (by simpa [limbRowInstructions] using rows ⟨0, by decide⟩)
  have enter : Runs image state (limbRowEntry state) 1 1 :=
    Runs.ordinary entryFetch (by rfl)
  have entryPc : (limbRowEntry state).pc = BitVec.ofNat 64
      (4096 + 4 * (start + if count = 0 then 15 else 1)) := by
    simp only [limbRowEntry_pc, counter, word_count_zero count countBound, pc]
    split
    · change BitVec.ofNat 64 _ + BitVec.ofNat 64 60 = _
      rw [← BitVec.ofNat_add]
      congr 1
    · change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
      rw [← BitVec.ofNat_add]
      congr 1
  obtain ⟨loop, exitPc, _, destinationEnd⟩ :=
    run_limbRowIterate image (limbRowEntry state) start count bounded countBound entryPc
      ((limbRowEntry_register state .x15).trans counter) code
      (fun i hi => by rw [limbRowEntry_register]; exact source i hi)
      (fun i hi => by
        rw [limbRowEntry_register]
        exact destination i (by omega))
  have exitFetch := fetch_of_code image _ (start + 15) (.base (.SD .x14 .x9 0))
    (by omega) exitPc (by simpa [limbRowInstructions, limbRowBody] using rows ⟨15, by decide⟩)
  have exitAccess : accessValid
      ((limbRowIterate count (limbRowEntry state)).getReg .x14) 8 = true := by
    rw [destinationEnd, limbRowEntry_register]
    exact destination count (by omega)
  have leave : Runs image (limbRowIterate count (limbRowEntry state))
      (limbRowEnd count state) 1 1 := by
    apply Runs.ordinary exitFetch
    change (if accessValid (_ + 0) 8 then some _ else none) = _
    exact if_pos (by simpa using exitAccess)
  convert enter.thenDo loop |>.thenDo leave using 1 <;> omega

def limbRowClobbers : List Reg :=
  [.x6, .x7, .x8, .x9, .x10, .x11, .x12, .x14, .x15]

attribute [local semireducible] limbRowBodyState

theorem limbRowBodyEnd_preserved (state : State) (reg : Reg)
    (preserved : reg ∉ limbRowClobbers) :
    (limbRowBodyEnd state).getReg reg = state.getReg reg := by
  apply (limbRowBodyEnd_beforeBranch_register state reg).trans
  cases reg <;> simp_all [limbRowClobbers] <;> rfl

theorem limbRowIterate_preserved (count : Nat) (state : State) (reg : Reg)
    (preserved : reg ∉ limbRowClobbers) :
    (limbRowIterate count state).getReg reg = state.getReg reg := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
      rw [limbRowIterate_succ]
      exact (ih (limbRowBodyEnd state)).trans (limbRowBodyEnd_preserved state reg preserved)

theorem limbRowEnd_preserved (count : Nat) (state : State) (reg : Reg)
    (preserved : reg ∉ limbRowClobbers) :
    (limbRowEnd count state).getReg reg = state.getReg reg := by
  have exitFrame (s : State) : (limbRowExit s).getReg reg = s.getReg reg := by
    simp [limbRowExit, execInstrBr, MachineState.getReg, MachineState.setMem,
      MachineState.setPC]
  exact (exitFrame (limbRowIterate count (limbRowEntry state))).trans
    ((limbRowIterate_preserved count (limbRowEntry state) reg preserved).trans
      (limbRowEntry_register state reg))

end HermiteSVP.RiscvCandidate
