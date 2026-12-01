import RiscvCandidate.ProgramDivRead

/-! Scan one numerator bit and perform the actual in-place remainder shift. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def headEnd (state : State) (remainderDigits : List Nat) : State :=
  ProgramShift.shiftEnd (scanEnd state) remainderDigits.length

def headCycles (state : State) (remainderDigits : List Nat) : Nat :=
  11 + ProgramShift.shiftCycles (scanEnd state) remainderDigits.length

def headDigits (state : State) (remainderDigits : List Nat) : List Nat :=
  shiftedDigits remainderDigits (selectedBit state).toNat

theorem scanEnd_stores (state : State) (address : Word) (negative : Bool)
    (digits : List Nat) (stored : Stores state address negative digits) :
    Stores (scanEnd state) address negative digits := by
  unfold Stores MachineState.getMem at *
  rw [scanEnd_memory]
  exact stored

theorem scanEnd_shiftFrame (state : State) :
    ProgramShift.frameBase (scanEnd state) = ProgramShift.frameBase state := by
  unfold ProgramShift.frameBase
  rw [scanEnd_register_frame state .x2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]

theorem headCycles_bound (state : State) (digits : List Nat) :
    headCycles state digits ≤ 38 + 12 * digits.length := by
  have bound := ProgramShift.shiftCycles_bound (scanEnd state) digits.length
  unfold headCycles
  omega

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

theorem run_head (state : State) (numeratorDigits remainderDigits : List Nat)
    (negative : Bool) (bit : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (numeratorStored : Stores state (state.getReg .x17) negative numeratorDigits)
    (remainderStored : Stores state remainderAddress false remainderDigits)
    (counter : state.getReg .x20 = BitVec.ofNat 64 (bit + 1))
    (inside : bit < 32 * numeratorDigits.length)
    (room : remainderDigits.length < 256)
    (numeratorSafe : SlotSafe (state.getReg .x17))
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramShift.frameBase state) 48)
    (frameDisjoint : RegionsDisjoint remainderAddress Program.integerBytes
      (ProgramShift.frameBase state) 48) :
    Runs Program.image state (headEnd state remainderDigits)
      (headCycles state remainderDigits) (headCycles state remainderDigits) := by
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
  have shift := ProgramShift.run_shift_stored (scanEnd state) remainderDigits
    (scanEnd_pc state running pc) stored room
    (by rw [scanEnd_target]; exact remainderSafe)
    (by rw [scanEnd_shiftFrame]; exact frameSafe)
    (by rw [scanEnd_target, scanEnd_shiftFrame]; exact frameDisjoint)
  exact scan.thenDo shift

theorem headEnd_stores (state : State) (remainderDigits : List Nat)
    (remainderStored : Stores state remainderAddress false remainderDigits)
    (room : remainderDigits.length < 256)
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramShift.frameBase state) 48)
    (frameDisjoint : RegionsDisjoint remainderAddress Program.integerBytes
      (ProgramShift.frameBase state) 48) :
    Stores (headEnd state remainderDigits) remainderAddress false
      (headDigits state remainderDigits) := by
  have stored : Stores (scanEnd state) ((scanEnd state).getReg .x10) false remainderDigits := by
    rw [scanEnd_target]
    exact scanEnd_stores state remainderAddress false remainderDigits remainderStored
  have result := ProgramShift.shiftEnd_stores (scanEnd state) remainderDigits stored
    (by rw [scanEnd_bit]; exact selectedBit_lt_two state) room
    (by rw [scanEnd_target]; exact remainderSafe)
    (by rw [scanEnd_shiftFrame]; exact frameSafe)
    (by rw [scanEnd_target, scanEnd_shiftFrame]; exact frameDisjoint)
  simpa only [scanEnd_target, scanEnd_bit, headEnd, headDigits] using result

theorem headEnd_pc (state : State) (remainderDigits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 868))
    (running : state.getReg .x20 ≠ 0)
    (room : remainderDigits.length < 256)
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramShift.frameBase state) 48)
    (frameDisjoint : RegionsDisjoint remainderAddress Program.integerBytes
      (ProgramShift.frameBase state) 48) :
    (headEnd state remainderDigits).pc = BitVec.ofNat 64 (4096 + 4 * 879) := by
  rw [headEnd, ProgramShift.shiftEnd_pc _ _ room
    (by rw [scanEnd_target]; exact remainderSafe)
    (by rw [scanEnd_shiftFrame]; exact frameSafe)
    (by rw [scanEnd_target, scanEnd_shiftFrame]; exact frameDisjoint),
    scanEnd_return state running pc]
  rfl

theorem headEnd_counter (state : State) (remainderDigits : List Nat)
    (room : remainderDigits.length < 256)
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramShift.frameBase state) 48)
    (frameDisjoint : RegionsDisjoint remainderAddress Program.integerBytes
      (ProgramShift.frameBase state) 48) :
    (headEnd state remainderDigits).getReg .x20 = bitIndex state := by
  rw [headEnd, ProgramShift.shiftEnd_registers _ _ room
    (by rw [scanEnd_target]; exact remainderSafe)
    (by rw [scanEnd_shiftFrame]; exact frameSafe)
    (by rw [scanEnd_target, scanEnd_shiftFrame]; exact frameDisjoint)
    .x20 (by decide) (by decide) (by decide) (by decide) (by decide),
    scanEnd_counter]

theorem headEnd_registers (state : State) (remainderDigits : List Nat)
    (room : remainderDigits.length < 256)
    (remainderSafe : SlotSafe remainderAddress)
    (frameSafe : RegionSafe (ProgramShift.frameBase state) 48)
    (frameDisjoint : RegionsDisjoint remainderAddress Program.integerBytes
      (ProgramShift.frameBase state) 48)
    (reg : Reg) (h1 : reg ≠ .x1) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6)
    (h7 : reg ≠ .x7) (h10 : reg ≠ .x10) (h11 : reg ≠ .x11) (h20 : reg ≠ .x20) :
    (headEnd state remainderDigits).getReg reg = state.getReg reg := by
  rw [headEnd, ProgramShift.shiftEnd_registers _ _ room
    (by rw [scanEnd_target]; exact remainderSafe)
    (by rw [scanEnd_shiftFrame]; exact frameSafe)
    (by rw [scanEnd_target, scanEnd_shiftFrame]; exact frameDisjoint) reg h5 h6 h7 h10 h11]
  exact scanEnd_register_frame state reg h1 h5 h6 h10 h11 h20

theorem headEnd_memory (state : State) (remainderDigits : List Nat)
    (room : remainderDigits.length < 256) (address : Word)
    (outsideRemainder : ∀ offset < 4096, address ≠ wordAddress remainderAddress offset)
    (outsideFrame : ∀ offset < 48,
      address ≠ wordAddress (ProgramShift.frameBase state) offset) :
    (headEnd state remainderDigits).getMem address = state.getMem address := by
  rw [headEnd, ProgramShift.shiftEnd_memory_frame]
  · exact congrFun (scanEnd_memory state) address
  · rw [scanEnd_target]
    exact outsideRemainder 8 (by decide)
  · intro i hi
    rw [scanEnd_target]
    exact outsideRemainder (16 + 8 * i) (by omega)
  · intro i
    rw [scanEnd_shiftFrame]
    exact outsideFrame (8 * i.val) (by omega)

attribute [irreducible] headEnd

end HermiteSVP.RiscvCandidate.ProgramDiv
