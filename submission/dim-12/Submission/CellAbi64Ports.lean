import Submission.CellAbi64Layout
import Submission.CellStartup64Input

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64

theorem input_limbs (p : Nat) (small : p ≤ 128) : inputLimbs p=1 := by
  have := widths p small
  omega

theorem input_offset (n i j : Nat) (row : i<n) (col : j<n) : 1+n*j+i+1 ≤ 1+n*n := by
  have bound := Nat.mul_le_mul_left n (show j+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at bound
  omega

theorem input_room (p n i j : Nat) (precision : p ≤ 128) (small : n ≤ 128) (row : i<n) (col : j<n) :
    DIMENSION_INPUT_BASE+8*(1+n*j+i)+8 ≤ outputBase p n ∧ outputBase p n<heap p n ∧ heap p n<2^64 := by
  have index := input_offset n i j row col
  have baseEq : outputBase p n = DIMENSION_INPUT_BASE+8*(1+n*n) := by
    rw [outputBase,riscvDimensionOutputBase,inputBytes,input_limbs p precision,Nat.mul_one]
  have outputs := Nat.mul_le_mul_left (8*n) (widths p precision).2.2.1
  have room := (layout_bounds p n precision small).2.2.2.1
  unfold scratchBytes heap at room
  unfold heap
  omega

theorem input_port (p n i j : Nat) (precision : p ≤ 128) (small : n ≤ 128) (row : i<n) (col : j<n) :
    NormalizedQuotientSafety.Read CellImage64.image (some (regions p n)) (inputAddress DIMENSION_INPUT_BASE n i j) := by
  have room := input_room p n i j precision small row col
  have addressBound : DIMENSION_INPUT_BASE+8*(1+n*j+i)<2^64 := by omega
  have contained : regionContains (regions p n).input (DIMENSION_INPUT_BASE+8*(1+n*j+i)) 8=true := by
    apply decide_eq_true
    change DIMENSION_INPUT_BASE ≤ DIMENSION_INPUT_BASE+8*(1+n*j+i) ∧
      DIMENSION_INPUT_BASE+8*(1+n*j+i)+8 ≤ DIMENSION_INPUT_BASE+inputBytes p n
    rw [inputBytes,input_limbs p precision,Nat.mul_one]
    have index := input_offset n i j row col
    omega
  refine ⟨?_,aligned_valid _ (by omega) (by simp [DIMENSION_INPUT_BASE,Nat.add_mod])⟩
  unfold MemoryCopy.allows inputAddress
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound,MemoryRegions.permits,contained,
    Bool.true_or]

theorem input_external (p n i j : Nat) (precision : p ≤ 128) (small : n ≤ 128) (row : i<n) (col : j<n) :
    External (heap p n) (inputAddress DIMENSION_INPUT_BASE n i j) := by
  have room := input_room p n i j precision small row col
  have addressBound : DIMENSION_INPUT_BASE+8*(1+n*j+i)<2^64 := by omega
  apply Or.inl
  simpa only [inputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound] using (by omega : DIMENSION_INPUT_BASE+8*(1+n*j+i)<heap p n)

theorem output_external (p n j : Nat) (precision : p ≤ 128) (small : n ≤ 128) (inside : j<n) :
    External (heap p n) (outputAddress (outputBase p n) j) := by
  have room := (layout_bounds p n precision small).2.2.2.2
  have outputs := Nat.mul_le_mul_left (8*n) (widths p precision).2.2.1
  have bound : outputBase p n+8*j<heap p n := by unfold heap;omega
  have addressBound : outputBase p n+8*j<2^64 := by omega
  apply Or.inl
  simpa only [outputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound] using bound

theorem output_data (p n : Nat) (precision : p ≤ 128) (small : n ≤ 128) (s : State)
    (global : s.getReg .x29=BitVec.ofNat 64 (heap p n)) (dimensionReg : s.getReg .x30=BitVec.ofNat 64 n)
    (destination : s.getMem (slotAddress (heap p n) 1)=BitVec.ofNat 64 (outputBase p n))
    (dimension : s.getMem (slotAddress (heap p n) 2)=BitVec.ofNat 64 n) :
    CellIo64.Loops.OutputData CellImage64.image (some (regions p n)) s (heap p n) (outputBase p n) n := by
  have outputs := Nat.mul_le_mul_left (8*n) (widths p precision).2.2.1
  have room := layout_bounds p n precision small
  refine ⟨small,global,dimensionReg,destination,dimension,room.2.2.2.1,by omega,
    scratch_access p n precision small,?_,fun j hj => output_external p n j precision small hj⟩
  intro j hj
  have capacity := Nat.mul_le_mul_left n (widths p precision).2.2.1
  exact (output_port p n j precision small (by omega)).2

end HermiteSVP.Lll.CellAbi64
