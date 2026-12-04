import RiscvCandidate.ProgramMemory

namespace HermiteSVP.RiscvCandidate.ProgramMemory

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

theorem copyDigitEnd_beforeBranch_register (state : State) (reg : Reg) :
    (copyDigitEnd state).getReg reg = (copyDigitState state 5).getReg reg := by
  rw [copyDigitEnd_eq]
  exact bne_register _ _ _ _ _

theorem copyDigitEnd_pointers (state : State) :
    (copyDigitEnd state).getReg .x10 = state.getReg .x10 + 8 ∧
      (copyDigitEnd state).getReg .x11 = state.getReg .x11 + 8 ∧
      (copyDigitEnd state).getReg .x6 = state.getReg .x6 + (-1) := by
  simp only [copyDigitEnd_beforeBranch_register]
  simp [copyDigitState, copyDigitInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC,
    MachineState.setMem, signExtend12]

theorem copyDigitEnd_preserves_register (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) :
    (copyDigitEnd state).getReg reg = state.getReg reg := by
  rw [copyDigitEnd_beforeBranch_register]
  simp [copyDigitState, copyDigitInstructions, execInstrBr, MachineState.setPC,
    MachineState.setMem, MachineState.getReg, MachineState.setReg,
    h5, h6, h10, h11]

private theorem ofNat_sub_one (count : Nat) :
    BitVec.ofNat 64 (count + 1) + (-1) = BitVec.ofNat 64 count := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp

private theorem ofNat_zero_iff (count : Nat) (bounded : count < 2 ^ 64) :
    BitVec.ofNat 64 count = 0#64 ↔ count = 0 := by
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    change count % 2 ^ 64 = 0 at h
    rwa [Nat.mod_eq_of_lt bounded] at h
  · rintro rfl
    rfl

theorem copyDigitEnd_counter (state : State) (count : Nat)
    (counter : state.getReg .x6 = BitVec.ofNat 64 (count + 1)) :
    (copyDigitEnd state).getReg .x6 = BitVec.ofNat 64 count := by
  rw [(copyDigitEnd_pointers state).2.2, counter, ofNat_sub_one]

theorem copyDigitEnd_pc (state : State) (count : Nat)
    (bounded : count < 2 ^ 64)
    (counter : state.getReg .x6 = BitVec.ofNat 64 (count + 1)) :
    (copyDigitEnd state).pc = if count = 0 then state.pc + 24 else state.pc := by
  have reg : (copyDigitState state 5).getReg .x6 = BitVec.ofNat 64 count := by
    rw [← copyDigitEnd_beforeBranch_register, copyDigitEnd_counter state count counter]
  have position := copyDigitState_pc state ⟨5, by decide⟩
  rw [copyDigitEnd_eq]
  generalize copyDigitState state 5 = before at *
  simp only [execInstrBr, reg, show before.getReg .x0 = 0#64 from rfl, bne_iff_ne]
  split
  · rename_i nonzero
    have hc : count ≠ 0 := fun h => nonzero ((ofNat_zero_iff count bounded).mpr h)
    simp [MachineState.setPC, signExtend13, position, BitVec.add_assoc, hc]
  · rename_i zero
    have hc : count = 0 := (ofNat_zero_iff count bounded).mp (not_ne_iff.mp zero)
    simp [MachineState.setPC, position, BitVec.add_assoc, hc]

def copyDigitsEnd (state : State) (count : Nat) : State :=
  (Nat.rec (motive := fun _ => State → State) id
    (fun _ previous input => previous (copyDigitEnd input)) count) state

@[simp] theorem copyDigitsEnd_zero (state : State) : copyDigitsEnd state 0 = state := rfl

@[simp] theorem copyDigitsEnd_succ (state : State) (count : Nat) :
    copyDigitsEnd state (count + 1) = copyDigitsEnd (copyDigitEnd state) count := rfl

theorem advance_address (address : BitVec 64) (i : Nat) :
    (address + 8) + BitVec.ofNat 64 (8 * i) =
      address + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [Nat.mul_add, BitVec.ofNat_add]
  simp only [Nat.mul_one]
  change (address + 8#64) + BitVec.ofNat 64 (8 * i) =
    address + (BitVec.ofNat 64 (8 * i) + 8#64)
  ac_rfl

/-- The concrete copy loop runs for six instructions per stored limb.
All load/store guards refer to the actual accessed addresses. -/
theorem run_copyDigits (state : State) (count : Nat)
    (bounded : count ≤ 256)
    (pc : 0 < count → state.pc = BitVec.ofNat 64 (4096 + 4 * 527))
    (counter : state.getReg .x6 = BitVec.ofNat 64 count)
    (source : ∀ i < count,
      accessValid (state.getReg .x11 + BitVec.ofNat 64 (8 * i)) 8 = true)
    (destination : ∀ i < count,
      accessValid (state.getReg .x10 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    Runs Program.image state (copyDigitsEnd state count) (6 * count) (6 * count) := by
  induction count generalizing state with
  | zero => exact Runs.zero _ _
  | succ count ih =>
    have first := run_copyDigit state (pc (by omega))
      (by simpa using source 0 (by omega))
      (by simpa using destination 0 (by omega))
    have nextPC : 0 < count →
        (copyDigitEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 527) := by
      intro positive
      rw [copyDigitEnd_pc state count (by omega) counter, if_neg (by omega)]
      exact pc (by omega)
    have nextSource : ∀ i < count, accessValid
        ((copyDigitEnd state).getReg .x11 + BitVec.ofNat 64 (8 * i)) 8 = true := by
      intro i hi
      rw [(copyDigitEnd_pointers state).2.1, advance_address]
      exact source (i + 1) (by omega)
    have nextDestination : ∀ i < count, accessValid
        ((copyDigitEnd state).getReg .x10 + BitVec.ofNat 64 (8 * i)) 8 = true := by
      intro i hi
      rw [(copyDigitEnd_pointers state).1, advance_address]
      exact destination (i + 1) (by omega)
    have next := ih (copyDigitEnd state) (by omega) nextPC
      (copyDigitEnd_counter state count counter) nextSource nextDestination
    change Runs Program.image state (copyDigitsEnd (copyDigitEnd state) count)
      (6 * (count + 1)) (6 * (count + 1))
    rw [show 6 * (count + 1) = 6 + 6 * count by omega]
    exact first.thenDo next

theorem copyDigitsEnd_preserves_register (state : State) (count : Nat) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) :
    (copyDigitsEnd state count).getReg reg = state.getReg reg := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    change (copyDigitsEnd (copyDigitEnd state) count).getReg reg = _
    rw [ih, copyDigitEnd_preserves_register state reg h5 h6 h10 h11]

theorem copyDigitsEnd_pointers (state : State) (count : Nat) :
    (copyDigitsEnd state count).getReg .x10 =
        state.getReg .x10 + BitVec.ofNat 64 (8 * count) ∧
      (copyDigitsEnd state count).getReg .x11 =
        state.getReg .x11 + BitVec.ofNat 64 (8 * count) := by
  induction count generalizing state with
  | zero => simp [copyDigitsEnd]
  | succ count ih =>
    change (copyDigitsEnd (copyDigitEnd state) count).getReg .x10 = _ ∧
      (copyDigitsEnd (copyDigitEnd state) count).getReg .x11 = _
    rw [(ih (copyDigitEnd state)).1, (ih (copyDigitEnd state)).2,
      (copyDigitEnd_pointers state).1, (copyDigitEnd_pointers state).2.1,
      advance_address, advance_address]
    exact ⟨rfl, rfl⟩

theorem copyDigitsEnd_pc (state : State) (count : Nat) (bounded : count ≤ 256)
    (counter : state.getReg .x6 = BitVec.ofNat 64 count) :
    (copyDigitsEnd state count).pc = if count = 0 then state.pc else state.pc + 24 := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    change (copyDigitsEnd (copyDigitEnd state) count).pc = _
    rw [ih (copyDigitEnd state) (by omega) (copyDigitEnd_counter state count counter),
      copyDigitEnd_pc state count (by omega) counter]
    by_cases zero : count = 0 <;> simp [zero]

theorem copyDigitsEnd_memory_frame (state : State) (count : Nat) (address : BitVec 64)
    (outside : ∀ i < count,
      address ≠ state.getReg .x10 + BitVec.ofNat 64 (8 * i)) :
    (copyDigitsEnd state count).getMem address = state.getMem address := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    have nextOutside : ∀ i < count,
        address ≠ (copyDigitEnd state).getReg .x10 + BitVec.ofNat 64 (8 * i) := by
      intro i hi
      rw [(copyDigitEnd_pointers state).1, advance_address]
      exact outside (i + 1) (by omega)
    change (copyDigitsEnd (copyDigitEnd state) count).getMem address = _
    rw [ih (copyDigitEnd state) nextOutside, copyDigitEnd_memory]
    exact if_neg (by simpa using outside 0 (by omega))

/-- Copying disjoint ranges preserves the initial source value of every cell. -/
theorem copyDigitsEnd_copied (state : State) (count : Nat)
    (distinct : Function.Injective
      (fun i : Fin count => state.getReg .x10 + BitVec.ofNat 64 (8 * i.val)))
    (disjoint : ∀ i < count, ∀ j < count,
      state.getReg .x11 + BitVec.ofNat 64 (8 * i) ≠
        state.getReg .x10 + BitVec.ofNat 64 (8 * j)) :
    ∀ i < count,
      (copyDigitsEnd state count).getMem
        (state.getReg .x10 + BitVec.ofNat 64 (8 * i)) =
      state.getMem (state.getReg .x11 + BitVec.ofNat 64 (8 * i)) := by
  induction count generalizing state with
  | zero => intro i hi; omega
  | succ count ih =>
    have nextDistinct : Function.Injective
        (fun i : Fin count => (copyDigitEnd state).getReg .x10 +
          BitVec.ofNat 64 (8 * i.val)) := by
      intro i j equal
      dsimp only at equal
      rw [(copyDigitEnd_pointers state).1, advance_address, advance_address] at equal
      have original := distinct (a₁ := ⟨i.val + 1, by omega⟩)
        (a₂ := ⟨j.val + 1, by omega⟩) equal
      apply Fin.ext
      have numeric := congrArg Fin.val original
      change i.val + 1 = j.val + 1 at numeric
      omega
    have nextDisjoint : ∀ i < count, ∀ j < count,
        (copyDigitEnd state).getReg .x11 + BitVec.ofNat 64 (8 * i) ≠
          (copyDigitEnd state).getReg .x10 + BitVec.ofNat 64 (8 * j) := by
      intro i hi j hj
      rw [(copyDigitEnd_pointers state).2.1, (copyDigitEnd_pointers state).1,
        advance_address, advance_address]
      exact disjoint (i + 1) (by omega) (j + 1) (by omega)
    intro i hi
    cases i with
    | zero =>
      have outside : ∀ j < count,
          state.getReg .x10 ≠ (copyDigitEnd state).getReg .x10 +
            BitVec.ofNat 64 (8 * j) := by
        intro j hj equal
        rw [(copyDigitEnd_pointers state).1, advance_address] at equal
        have original := distinct (a₁ := ⟨0, by omega⟩)
          (a₂ := ⟨j + 1, by omega⟩) (by simpa using equal)
        have numeric := congrArg Fin.val original
        change 0 = j + 1 at numeric
        omega
      have frame := copyDigitsEnd_memory_frame (copyDigitEnd state) count
        (state.getReg .x10) outside
      change (copyDigitsEnd (copyDigitEnd state) count).getMem
        (state.getReg .x10 + BitVec.ofNat 64 (8 * 0)) = _
      simpa [copyDigitEnd_memory] using frame
    | succ i =>
      have output := ih (copyDigitEnd state) nextDistinct nextDisjoint i (by omega)
      rw [(copyDigitEnd_pointers state).1, (copyDigitEnd_pointers state).2.1,
        advance_address, advance_address, copyDigitEnd_memory] at output
      have notFirst : state.getReg .x11 + BitVec.ofNat 64 (8 * (i + 1)) ≠
          state.getReg .x10 := by
        simpa using disjoint (i + 1) (by omega) 0 (by omega)
      rw [if_neg notFirst] at output
      exact output

end HermiteSVP.RiscvCandidate.ProgramMemory
