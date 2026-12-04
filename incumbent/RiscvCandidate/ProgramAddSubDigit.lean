import RiscvCandidate.ProgramAddSubInputs

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def digitEnd (addition : Bool) (state : State) : State :=
  coreStoredEnd addition (inputsEnd addition state)

def digitSteps (addition : Bool) (state : State) : Nat := inputSteps addition state + 9

def digitAddress (state : State) : BitVec 64 :=
  state.getReg .x16 + (state.getReg .x22 <<< 3) + 16

def digitResult (addition : Bool) (left right carry : Nat) : Nat × Nat :=
  if addition then ((left + right + carry) % limbBase, (left + right + carry) / limbBase)
  else subLimb left right carry

theorem digitResult_bounds (addition : Bool) (left right carry : Nat)
    (hl : left < limbBase) (hr : right < limbBase) (hc : carry < 2) :
    (digitResult addition left right carry).1 < limbBase ∧
      (digitResult addition left right carry).2 < 2 := by
  cases addition
  · exact ⟨(subLimb_correct left right carry hl hr hc).1,
      (subLimb_correct left right carry hl hr hc).2.1⟩
  · exact ⟨(addLimb_correct left right carry hl hr hc).1,
      (addLimb_correct left right carry hl hr hc).2.1⟩

theorem run_digit (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true)
    (sourceLeft : accessValid (state.getReg .x17 + (state.getReg .x22 <<< 3) + 16) 8 = true)
    (sourceRight : accessValid (state.getReg .x18 + (state.getReg .x22 <<< 3) + 16) 8 = true)
    (destination : accessValid (digitAddress state) 8 = true) :
    Runs Program.image state (digitEnd addition state)
      (digitSteps addition state) (digitSteps addition state) := by
  have address : accessValid
      ((inputsEnd addition state).getReg .x16 + (inputsEnd addition state).getReg .x5 + 16) 8 =
      true := by
    rw [inputsEnd_preserves_register addition state .x16 (by decide) (by decide) (by decide),
      inputsEnd_offset]
    exact destination
  exact (run_inputs addition state pc active sourceLeft sourceRight).thenDo
    (run_coreStored addition (inputsEnd addition state)
      (inputsEnd_pc addition state pc active) address)

theorem digitSteps_bound (addition : Bool) (state : State) :
    digitSteps addition state ≤ if addition then 19 else 17 := by
  have bounded := inputSteps_bound addition state
  unfold digitSteps
  cases addition <;> simp_all

theorem digitEnd_pc (addition : Bool) (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (active : digitActive addition state = true) :
    (digitEnd addition state).pc =
      BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition) := by
  exact coreStoredEnd_pc addition (inputsEnd addition state)
    (inputsEnd_pc addition state pc active)

theorem digitEnd_counter (addition : Bool) (state : State) :
    (digitEnd addition state).getReg .x22 = state.getReg .x22 + 1 := by
  rw [digitEnd, coreStoredEnd_counter,
    inputsEnd_preserves_register addition state .x22 (by decide) (by decide) (by decide)]

theorem digitEnd_preserves_register (addition : Bool) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h8 : reg ≠ .x8) (h22 : reg ≠ .x22) (h23 : reg ≠ .x23) :
    (digitEnd addition state).getReg reg = state.getReg reg := by
  rw [digitEnd,
    coreStoredEnd_preserves_register addition _ reg h5 h7 h8 h22 h23,
    inputsEnd_preserves_register addition state reg h5 h6 h7]

theorem digitEnd_memory (addition : Bool) (state : State) (address : BitVec 64) :
    (digitEnd addition state).getMem address =
      if address = digitAddress state then
        (coreEnd addition (inputsEnd addition state)).getReg .x8 else state.getMem address := by
  rw [digitEnd, coreStoredEnd_memory,
    inputsEnd_preserves_register addition state .x16 (by decide) (by decide) (by decide),
    inputsEnd_offset, inputsEnd_memory]
  rfl

theorem digitEnd_exact (addition : Bool) (state : State)
    (left : ((inputsEnd addition state).getReg .x6).toNat < limbBase)
    (right : ((inputsEnd addition state).getReg .x7).toNat < limbBase)
    (carry : (state.getReg .x23).toNat < 2) :
    let result := digitResult addition
      ((inputsEnd addition state).getReg .x6).toNat
      ((inputsEnd addition state).getReg .x7).toNat (state.getReg .x23).toNat
    ((digitEnd addition state).getMem (digitAddress state)).toNat = result.1 ∧
      ((digitEnd addition state).getReg .x23).toNat = result.2 := by
  dsimp
  have inputCarry : (inputsEnd addition state).getReg .x23 = state.getReg .x23 :=
    inputsEnd_preserves_register addition state .x23 (by decide) (by decide) (by decide)
  rw [digitEnd_memory, if_pos rfl]
  change _ ∧ ((coreStoredEnd addition (inputsEnd addition state)).getReg .x23).toNat = _
  rw [coreStoredEnd_carry]
  cases addition
  · simpa only [digitResult, Bool.false_eq_true, if_false, inputCarry] using
      subCore_exact (inputsEnd false state) left right (by simpa only [inputCarry] using carry)
  · simpa only [digitResult, if_true, inputCarry] using
      addCore_exact (inputsEnd true state) left right (by simpa only [inputCarry] using carry)

attribute [irreducible] digitEnd

end HermiteSVP.RiscvCandidate.ProgramAddSub
