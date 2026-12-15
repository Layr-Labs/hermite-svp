import Submission.CellStartup64Input
import Submission.CellImage64
import InputLayout

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64

def spaceBound : Nat := 44120224
def outputBase (n : Nat) : Nat := DIMENSION_INPUT_BASE+8*(1+n*n)
def heap (n : Nat) : Nat := outputBase n+8*n
def fixedBits (n : Nat) : Nat := 2112+8*(13972+8*(1+n*n)+8*n)
def regions (n : Nat) : MemoryRegions :=
  ⟨(DIMENSION_INPUT_BASE,8*(1+n*n)),(outputBase n,8*n),(heap n,(spaceBound-fixedBits n)/8)⟩

theorem input_limbs (p : Nat) (small : p ≤ 64) : inputLimbs p=1 := by
  interval_cases p <;> decide

theorem output_limbs (p : Nat) (small : p ≤ 64) : outputLimbs p 3278560231 1059990848=1 := by
  interval_cases p <;> decide

theorem image_bytes : CellImage64.image.byteSize=13972 := by
  rw [Image.byteSize,CellImage64.code_length,CellImage64.data_empty]
  rfl

theorem image_dataBase : dataBase CellImage64.image=2^64 := by
  rw [dataBase,CellImage64.data_empty]
  rfl

theorem output_base (p n : Nat) (small : p ≤ 64) : riscvDimensionOutputBase p n=outputBase n := by
  rw [riscvDimensionOutputBase,inputBytes,input_limbs p small,Nat.mul_one]
  rfl

theorem fixed_bits (p n : Nat) (small : p ≤ 64) :
    fixedSpaceBits p n CellImage64.image 3278560231 1059990848=fixedBits n := by
  rw [fixedSpaceBits,image_bytes,inputBytes,outputBytes,input_limbs p small,output_limbs p small]
  simp only [Nat.mul_one,fixedBits,WORD_BITS]


theorem regions_eq (p n : Nat) (small : p ≤ 64) :
    dimensionRegions p n CellImage64.image spaceBound 3278560231 1059990848=regions n := by
  rw [dimensionRegions,inputBytes,input_limbs p small,output_base p n small,outputBytes,output_limbs p small,fixed_bits p n small]
  simp only [Nat.mul_one,regions,heap]


theorem square_bound (n : Nat) (small : n ≤ 64) : n*n ≤ 4096 := by
  exact Nat.mul_le_mul small small

theorem layout_bounds (n : Nat) (small : n ≤ 64) :
    fixedBits n ≤ spaceBound ∧ scratchBytes ≤ (spaceBound-fixedBits n)/8 ∧
    heap n+(spaceBound-fixedBits n)/8 ≤ 2^64 ∧ heap n+scratchBytes ≤ 2^64 ∧
    outputBase n+8*n ≤ 2^64 := by
  have square := square_bound n small
  unfold fixedBits spaceBound heap outputBase DIMENSION_INPUT_BASE scratchBytes
  omega

theorem layout (p n : Nat) (precision : p ≤ 64) (small : n ≤ 64) :
    DimensionLayoutValid p n CellImage64.image spaceBound 3278560231 1059990848 := by
  unfold DimensionLayoutValid
  rw [regions_eq p n precision,image_bytes,fixed_bits p n precision,image_dataBase]
  exact ⟨by decide,(layout_bounds n small).1,(layout_bounds n small).2.2.1⟩

theorem heap_aligned (n : Nat) : heap n%8=0 := by
  simp [heap,outputBase,DIMENSION_INPUT_BASE,Nat.add_mod]

theorem aligned_valid (address : Nat) (room : address+8 ≤ 2^64) (aligned : address%8=0) :
    accessValid (BitVec.ofNat 64 address) 8=true := by
  have bound : address<2^64 := by omega
  simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,MEMORY_BYTES,
    room,aligned,decide_true,Bool.and_self]

theorem scratch_access (n : Nat) (small : n ≤ 64) : CellPorts64.Access CellImage64.image (some (regions n)) (heap n) := by
  refine ⟨heap_aligned n,?_⟩
  intro offset inside aligned
  have bounds := layout_bounds n small
  have room : heap n+offset+8 ≤ 2^64 := by omega
  have addressBound : heap n+offset<2^64 := by omega
  have contained : regionContains (regions n).scratch (heap n+offset) 8=true := by
    unfold regionContains regions
    simp only [decide_eq_true_eq]
    omega
  have valid := aligned_valid (heap n+offset) room (by have alignment:=heap_aligned n;omega)
  refine ⟨?_,?_,valid⟩
  all_goals
    unfold MemoryCopy.allows
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound,MemoryRegions.permits,contained,
      Bool.or_true,Bool.true_or]

end HermiteSVP.Lll.CellAbi64
