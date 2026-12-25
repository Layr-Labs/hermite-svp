import Submission.CellPorts64
import Submission.CellControl64

set_option autoImplicit false
namespace HermiteSVP.Lll.CellIo64
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64

def inputAddress (base n i j : Nat) : Word := BitVec.ofNat 64 (base+8*(1+n*j+i))
def outputAddress (base j : Nat) : Word := BitVec.ofNat 64 (base+8*j)
def External (heap : Nat) (address : Word) : Prop := address.toNat<heap ∨ heap+scratchBytes≤address.toNat

theorem external_cell (heap : Nat) (address : Word) (outside : External heap address)
    (space : heap+scratchBytes≤2^64) (cell : Cell) (placed : cell.placed)
    (i : Nat) (inside : i<cell.kind.capacity+2) : address≠cell.wordAddress heap i := by
  intro equal
  unfold External at outside
  rw [equal,cell.word_nat heap placed space i inside] at outside
  have bounds := cell.bounds placed
  unfold Cell.finish Kind.stride at bounds
  omega

theorem external_control (heap : Nat) (address : Word) (outside : External heap address)
    (space : heap+scratchBytes≤2^64) (slot : Nat) (inside : slot<64) : address≠slotAddress heap slot := by
  intro equal
  unfold External at outside
  rw [equal,address_nat heap slot space inside] at outside
  unfold scratchBytes at outside
  omega

theorem outputAddress_apart (base n i j : Nat) (space : base+8*n≤2^64)
    (hi : i<n) (hj : j<n) (different : i≠j) : outputAddress base i≠outputAddress base j := by
  have left : base+8*i<2^64 := by omega
  have right : base+8*j<2^64 := by omega
  intro equal
  have values := congrArg BitVec.toNat equal
  simp only [outputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right] at values
  omega

end HermiteSVP.Lll.CellIo64
