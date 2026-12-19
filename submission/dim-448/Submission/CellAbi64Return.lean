import Submission.CellAbi64Layout
import Submission.CellOuter64Output

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64

theorem output_external (p n j : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) (inside : j<n*limbs p) :
    External (heap p n) (outputAddress (outputBase p n) j) := by
  have room := (layout_bounds p n precision small).2.2.2.2
  rw [Nat.mul_assoc] at room
  have bound : outputBase p n+8*j<heap p n := by rw [heap,Nat.mul_assoc];omega
  have addressBound : outputBase p n+8*j<2^64 := by omega
  apply Or.inl
  simpa only [outputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound] using bound

theorem output_data (p n : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) (s : State)
    (global : s.getReg .x29=BitVec.ofNat 64 (heap p n)) (dimensionReg : s.getReg .x30=BitVec.ofNat 64 n)
    (destination : s.getMem (slotAddress (heap p n) 1)=BitVec.ofNat 64 (outputBase p n))
    (dimension : s.getMem (slotAddress (heap p n) 2)=BitVec.ofNat 64 n) :
    CellIo64.Loops.OutputData CellImage64.image (some (regions p n)) s (heap p n) (outputBase p n) n (limbs p) := by
  have room := layout_bounds p n precision small
  have width := widths p precision
  exact ⟨small,global,dimensionReg,destination,dimension,room.2.2.2.1,width.2.2.1,by omega,
    by rw [heap,Nat.mul_assoc],scratch_access p n precision small,
    fun j hj => (output_port p n j precision small hj).2,fun j hj => output_external p n j precision small hj⟩

end HermiteSVP.Lll.CellAbi64
