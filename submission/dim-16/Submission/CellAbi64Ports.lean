import Submission.CellAbi64Layout

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64

theorem input_offset (n i j : Nat) (row : i<n) (col : j<n) : 1+n*j+i+1 ≤ 1+n*n := by
  have bound := Nat.mul_le_mul_left n (show j+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at bound
  omega

theorem input_room (n i j : Nat) (small : n ≤ 16) (row : i<n) (col : j<n) :
    DIMENSION_INPUT_BASE+8*(1+n*j+i)+8 ≤ outputBase n ∧ outputBase n<heap n ∧ heap n<2^64 := by
  have index := input_offset n i j row col
  have square := square_bound n small
  unfold heap outputBase DIMENSION_INPUT_BASE
  omega

theorem input_port (n i j : Nat) (small : n ≤ 16) (row : i<n) (col : j<n) :
    NormalizedQuotientSafety.Read CellImage64.image (some (regions n)) (inputAddress DIMENSION_INPUT_BASE n i j) := by
  have room := input_room n i j small row col
  have addressBound : DIMENSION_INPUT_BASE+8*(1+n*j+i)<2^64 := by omega
  have contained : regionContains (regions n).input (DIMENSION_INPUT_BASE+8*(1+n*j+i)) 8=true := by
    unfold regionContains regions
    simp only [decide_eq_true_eq]
    have index := input_offset n i j row col
    omega
  refine ⟨?_,aligned_valid _ (by omega) (by simp [DIMENSION_INPUT_BASE,Nat.add_mod])⟩
  unfold MemoryCopy.allows inputAddress
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound,MemoryRegions.permits,contained,
    Bool.true_or]

theorem input_external (n i j : Nat) (small : n ≤ 16) (row : i<n) (col : j<n) :
    External (heap n) (inputAddress DIMENSION_INPUT_BASE n i j) := by
  have room := input_room n i j small row col
  have addressBound : DIMENSION_INPUT_BASE+8*(1+n*j+i)<2^64 := by omega
  apply Or.inl
  simpa only [inputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound] using (by omega : DIMENSION_INPUT_BASE+8*(1+n*j+i)<heap n)

theorem output_port (n j : Nat) (small : n ≤ 16) (inside : j<n) :
    Digit32OutputWord.Write CellImage64.image (some (regions n)) (outputAddress (outputBase n) j) := by
  have room := layout_bounds n small
  have bound : outputBase n+8*j+8 ≤ outputBase n+8*n := by omega
  have addressBound : outputBase n+8*j<2^64 := by omega
  have contained : regionContains (regions n).output (outputBase n+8*j) 8=true := by
    unfold regionContains regions
    simp only [decide_eq_true_eq]
    omega
  have valid := aligned_valid (outputBase n+8*j) (by omega) (by simp [outputBase,DIMENSION_INPUT_BASE,Nat.add_mod])
  refine ⟨?_,valid⟩
  unfold MemoryCopy.allows outputAddress
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound,MemoryRegions.permits,contained,
    Bool.or_true,Bool.true_or]

theorem output_external (n j : Nat) (small : n ≤ 16) (inside : j<n) :
    External (heap n) (outputAddress (outputBase n) j) := by
  have room := layout_bounds n small
  have bound : outputBase n+8*j<heap n := by unfold heap;omega
  have addressBound : outputBase n+8*j<2^64 := by omega
  apply Or.inl
  simpa only [outputAddress,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound] using bound

theorem output_data (n : Nat) (small : n ≤ 16) (s : State)
    (global : s.getReg .x29=BitVec.ofNat 64 (heap n)) (dimensionReg : s.getReg .x30=BitVec.ofNat 64 n)
    (destination : s.getMem (slotAddress (heap n) 1)=BitVec.ofNat 64 (outputBase n))
    (dimension : s.getMem (slotAddress (heap n) 2)=BitVec.ofNat 64 n) :
    CellIo64.Loops.OutputData CellImage64.image (some (regions n)) s (heap n) (outputBase n) n :=
  ⟨small,global,dimensionReg,destination,dimension,(layout_bounds n small).2.2.2.1,
    (layout_bounds n small).2.2.2.2,scratch_access n small,
    fun j hj => output_port n j small hj,fun j hj => output_external n j small hj⟩

end HermiteSVP.Lll.CellAbi64
