import RiscvCandidate.ProgramDivRead
import RiscvCandidate.ProgramLeafShift

/-! Scan one numerator bit and perform the actual in-place remainder shift. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def headDigits (state : State) (remainderDigits : List Nat) : List Nat :=
  shiftedDigits remainderDigits (selectedBit state).toNat

theorem scanEnd_stores (state : State) (address : Word) (negative : Bool)
    (digits : List Nat) (stored : Stores state address negative digits) :
    Stores (scanEnd state) address negative digits := by
  unfold Stores MachineState.getMem at *
  rw [scanEnd_memory]
  exact stored

theorem headDigits_value (state : State) (numeratorDigits remainderDigits : List Nat)
    (negative : Bool) (bit : Nat)
    (numeratorStored : Stores state (state.getReg .x17) negative numeratorDigits)
    (remainderStored : Stores state remainderAddress false remainderDigits)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * numeratorDigits.length) :
    limbValue (headDigits state remainderDigits) =
      2 * limbValue remainderDigits + (Nat.testBit (limbValue numeratorDigits) bit).toNat := by
  rw [headDigits, shiftedDigits_value remainderDigits _
    remainderStored.2.2.2.1 (selectedBit_lt_two state)]
  rw [selectedBit_toNat state numeratorDigits negative numeratorStored bit counter inside]

structure HeadResult (start finish : State) (remainder : List Nat) : Prop where
  pc : finish.pc = BitVec.ofNat 64 (4096+4*879)
  stored : Stores finish remainderAddress false (headDigits start remainder)
  registers : ∀ reg ∈ [Reg.x2,.x16,.x17,.x18,.x19], finish.getReg reg = start.getReg reg
  counter : finish.getReg .x20 = bitIndex start
  memory : ∀ address, (∀ offset < 4096, address ≠ wordAddress remainderAddress offset) →
    finish.getMem address = start.getMem address

theorem run_head (state : State) (numeratorDigits remainderDigits : List Nat)
    (negative : Bool) (bit : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (numeratorStored : Stores state (state.getReg .x17) negative numeratorDigits)
    (remainderStored : Stores state remainderAddress false remainderDigits)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * numeratorDigits.length)
    (room : remainderDigits.length < 256)
    (numeratorSafe : SlotSafe (state.getReg .x17))
    (remainderSafe : SlotSafe remainderAddress) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 23+9*remainderDigits.length ∧ HeadResult state finish remainderDigits := by
  have bounded := numeratorStored.2.2.1
  have small : bit + 1 < 2 ^ 64 := by change numeratorDigits.length ≤ 256 at bounded; omega
  have running : state.getReg .x20 ≠ 0 := by
    rw [counter]
    intro equal
    have := congrArg BitVec.toNat equal
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
    change bit + 1 = 0 at this
    omega
  have scan := run_scan state pc running
    (bitAddress_access state numeratorDigits negative numeratorStored numeratorSafe bit counter inside)
  have stored : Stores (scanEnd state) ((scanEnd state).getReg .x10) false remainderDigits := by
    rw [scanEnd_target]
    exact scanEnd_stores state remainderAddress false remainderDigits remainderStored
  obtain ⟨finish,steps,shift,amortized,result⟩ := LeafShift.run_shift (scanEnd state) remainderDigits
    (scanEnd_pc state running pc) stored (by rw [scanEnd_bit]; exact selectedBit_lt_two state)
    room (by rw [scanEnd_target]; exact remainderSafe)
  have growth : (shiftedDigits remainderDigits ((scanEnd state).getReg .x11).toNat).length ≤
      remainderDigits.length+1 := by
    rw [shiftedDigits_length remainderDigits _ stored.2.2.2.1
      (by rw [scanEnd_bit]; exact selectedBit_lt_two state)]
    split <;> omega
  refine ⟨finish,11+steps,scan.thenDo shift,by omega,?_,?_,?_,?_,?_⟩
  · change finish.pc = _
    rw [result.pc,scanEnd_return state running pc]
    rfl
  · simpa only [headDigits,scanEnd_target,scanEnd_bit] using result.stored
  · intro reg member
    have stable : reg ∈ [Reg.x1,.x2,.x10,.x11,.x16,.x17,.x18,.x19,.x20] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
      tauto
    refine (result.stable reg stable).trans ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;>
      exact scanEnd_register_frame state _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
  · exact (result.stable .x20 (by simp)).trans (scanEnd_counter state)
  · intro address outside
    exact (result.memory address (by rwa [scanEnd_target])).trans (congrFun (scanEnd_memory state) address)

end HermiteSVP.RiscvCandidate.ProgramDiv
