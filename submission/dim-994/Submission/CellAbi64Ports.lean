import Submission.CellAbi64Layout
import Submission.CellStartup64Input

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64

theorem input_offset (n i j : Nat) (row : i<n) (col : j<n) : 1+n*j+i+1 ≤ 1+n*n := by
  have bound := Nat.mul_le_mul_left n (show j+1 ≤ n by omega)
  rw [Nat.mul_add,Nat.mul_one] at bound
  omega

theorem base_eq (p n : Nat) : outputBase p n=DIMENSION_INPUT_BASE+8+8*n*n*inputLimbs p := by
  unfold outputBase riscvDimensionOutputBase inputBytes
  ring

theorem input_ports (p n i j k : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) (row : i<n)
    (col : j<n) (index : k < inputLimbs p) :
    NormalizedQuotientSafety.Read CellImage64.image (some (regions p n))
      (inputWideAddress DIMENSION_INPUT_BASE n (inputLimbs p) i j k) ∧
    External (heap p n) (inputWideAddress DIMENSION_INPUT_BASE n (inputLimbs p) i j k) := by
  have h := input_offset n i j row col
  have limit := Nat.mul_le_mul_right (inputLimbs p) (show n*j+i+1≤n*n by omega)
  rw [Nat.add_mul,Nat.one_mul] at limit
  let a := DIMENSION_INPUT_BASE+8*(1+(n*j+i)*inputLimbs p+k)
  have inside : DIMENSION_INPUT_BASE ≤ a ∧ a+8 ≤ DIMENSION_INPUT_BASE+inputBytes p n := by
    unfold a inputBytes
    omega
  have space := (layout_bounds p n precision small).2.2.2.1
  have endpos : DIMENSION_INPUT_BASE+inputBytes p n ≤ heap p n := Nat.le_add_right _ _
  have bound : a < 2^64 := by omega
  have valid := aligned_valid a (by omega) (by simp [a,DIMENSION_INPUT_BASE,Nat.add_mod])
  have contained : regionContains (regions p n).input a 8=true := decide_eq_true inside
  change NormalizedQuotientSafety.Read CellImage64.image (some (regions p n)) (BitVec.ofNat 64 a) ∧
    External (heap p n) (BitVec.ofNat 64 a)
  refine ⟨⟨?_,valid⟩,Or.inl ?_⟩
  · simp only [MemoryCopy.allows,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,MemoryRegions.permits,contained,Bool.true_or]
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    omega

end HermiteSVP.Lll.CellAbi64
