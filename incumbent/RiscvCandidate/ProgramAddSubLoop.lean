import RiscvCandidate.ProgramAddSubDigit
import RiscvCandidate.ProgramLayout
import Mathlib.Logic.Function.Iterate

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def loopState (addition : Bool) (state : State) (count : Nat) : State :=
  (digitEnd addition)^[count] state

theorem loopState_zero (addition : Bool) (state : State) :
    loopState addition state 0 = state := rfl

theorem loopState_succ (addition : Bool) (state : State) (count : Nat) :
    loopState addition state (count + 1) = digitEnd addition (loopState addition state count) :=
  Function.iterate_succ_apply' _ _ _

theorem loopState_preserves_register (addition : Bool) (state : State) (count : Nat) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h8 : reg ≠ .x8) (h22 : reg ≠ .x22) (h23 : reg ≠ .x23) :
    (loopState addition state count).getReg reg = state.getReg reg := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [loopState_succ, digitEnd_preserves_register addition _ reg h5 h6 h7 h8 h22 h23, ih]

theorem loopState_counter (addition : Bool) (state : State) (count : Nat) :
    (loopState addition state count).getReg .x22 =
      state.getReg .x22 + BitVec.ofNat 64 count := by
  induction count with
  | zero => simp [loopState]
  | succ count ih =>
    rw [loopState_succ, digitEnd_counter, ih, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem word_nat (n : Nat) (bound : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem counter_shift (index : Nat) (bound : index ≤ 256) :
    BitVec.ofNat 64 index <<< 3 = BitVec.ofNat 64 (8 * index) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : index < 2 ^ 64)]
  congr 1
  omega

theorem loopState_active (addition : Bool) (state : State) (count start limit : Nat)
    (before : start + count < limit) (bound : limit ≤ 256)
    (counter : state.getReg .x22 = BitVec.ofNat 64 start)
    (length : state.getReg (digitLimit addition) = BitVec.ofNat 64 limit) :
    digitActive addition (loopState addition state count) = true := by
  unfold digitActive
  rw [loopState_counter, counter, ← BitVec.ofNat_add]
  have preserved : (loopState addition state count).getReg (digitLimit addition) =
      state.getReg (digitLimit addition) := by
    apply loopState_preserves_register <;> cases addition <;> decide
  rw [preserved, length]
  simp only [BitVec.ult, word_nat (start + count) (by omega),
    word_nat limit (by omega), decide_eq_true_eq]
  exact before

theorem loopState_pc (addition : Bool) (state : State) (count start limit : Nat)
    (within : start + count ≤ limit) (bound : limit ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (counter : state.getReg .x22 = BitVec.ofNat 64 start)
    (length : state.getReg (digitLimit addition) = BitVec.ofNat 64 limit) :
    (loopState addition state count).pc =
      BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition) := by
  induction count with
  | zero => exact pc
  | succ count ih =>
    rw [loopState_succ]
    exact digitEnd_pc addition _ (ih (by omega))
      (loopState_active addition state count start limit (by omega) bound counter length)

theorem loopState_access (addition : Bool) (state : State) (count start limit : Nat)
    (before : start + count < limit) (bound : limit ≤ 256)
    (counter : state.getReg .x22 = BitVec.ofNat 64 start)
    (base : Reg) (h5 : base ≠ .x5) (h6 : base ≠ .x6) (h7 : base ≠ .x7)
    (h8 : base ≠ .x8) (h22 : base ≠ .x22) (h23 : base ≠ .x23)
    (safe : SlotSafe (state.getReg base)) :
    accessValid ((loopState addition state count).getReg base +
      ((loopState addition state count).getReg .x22 <<< 3) + 16) 8 = true := by
  rw [loopState_preserves_register addition state count base h5 h6 h7 h8 h22 h23,
    loopState_counter, counter, ← BitVec.ofNat_add, counter_shift _ (by omega)]
  have valid := slotLimb_access safe (start + count) (by
    change start + count < 256
    omega)
  convert valid using 1
  unfold wordAddress
  rw [BitVec.ofNat_add]
  congr 1
  change (state.getReg base + BitVec.ofNat 64 (8 * (start + count))) + 16#64 =
    state.getReg base + (16#64 + BitVec.ofNat 64 (8 * (start + count)))
  ac_rfl

def loopSteps (addition : Bool) (state : State) (count : Nat) : Nat :=
  ∑ i ∈ Finset.range count, digitSteps addition (loopState addition state i)

theorem loopSteps_bound (addition : Bool) (state : State) (count : Nat) :
    loopSteps addition state count ≤ 19 * count := by
  calc
    _ ≤ ∑ _i ∈ Finset.range count, 19 := by
      apply Finset.sum_le_sum
      intro i hi
      have bound := digitSteps_bound addition (loopState addition state i)
      cases addition <;> simp_all <;> omega
    _ = _ := by simp [Nat.mul_comm]

/-- Execute the entire fixed-count magnitude loop with all actual memory guards.
The returned state is still at the loop guard, ready to take its exit branch. -/
theorem run_loop (addition : Bool) (state : State) (count start limit : Nat)
    (within : start + count ≤ limit) (bound : limit ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * digitLoopIndex addition))
    (counter : state.getReg .x22 = BitVec.ofNat 64 start)
    (length : state.getReg (digitLimit addition) = BitVec.ofNat 64 limit)
    (destination : SlotSafe (state.getReg .x16))
    (sourceLeft : SlotSafe (state.getReg .x17))
    (sourceRight : SlotSafe (state.getReg .x18)) :
    Runs Program.image state (loopState addition state count)
      (loopSteps addition state count) (loopSteps addition state count) := by
  induction count with
  | zero => simpa [loopSteps, loopState_zero] using Runs.zero Program.image state
  | succ count ih =>
    have first := ih (by omega)
    have last := run_digit addition (loopState addition state count)
      (loopState_pc addition state count start limit (by omega) bound pc counter length)
      (loopState_active addition state count start limit (by omega) bound counter length)
      (loopState_access addition state count start limit (by omega) bound counter
        .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sourceLeft)
      (loopState_access addition state count start limit (by omega) bound counter
        .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sourceRight)
      (loopState_access addition state count start limit (by omega) bound counter
        .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) destination)
    simpa only [loopState_succ, loopSteps, Finset.sum_range_succ] using first.thenDo last

attribute [irreducible] loopState

end HermiteSVP.RiscvCandidate.ProgramAddSub
