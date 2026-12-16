import Submission.CellImage64
import Submission.CellPorts64
import InputLayout

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64

def spaceBound : Nat := 1199986886720
def limbs (p : Nat) := outputLimbs p 115792089237316195423570985008687907853269984665640564039457584007913129639936 1
def outputBase (p n : Nat) := riscvDimensionOutputBase p n
def heap (p n : Nat) := outputBase p n + 8*n*limbs p
def regions (p n : Nat) := dimensionRegions p n CellImage64.image spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1

theorem widths (p : Nat) (small : p ≤ 1024) :
    1 ≤ inputLimbs p ∧ inputLimbs p ≤ 5 ∧ 1 ≤ limbs p ∧ limbs p ≤ 9 := by
  have quarter : p ⌈/⌉ 4 ≤ 256 := (ceilDiv_le_iff_le_mul (by decide)).mpr (by omega)
  have width : riscvDimensionEntryBits p ≤ 272 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    omega
  have positive : ∀ (w : Nat), 0 < w → 1 ≤ w ⌈/⌉ WORD_BITS := by
    intro w hw
    by_contra h
    have := (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).mp (show w ⌈/⌉ WORD_BITS ≤ 0 by omega)
    rw [Nat.mul_zero] at this
    omega
  change 1 ≤ (riscvDimensionEntryBits p+1) ⌈/⌉ WORD_BITS ∧
    (riscvDimensionEntryBits p+1) ⌈/⌉ WORD_BITS ≤ 5 ∧
    1 ≤ (riscvDimensionEntryBits p+10+257+1) ⌈/⌉ WORD_BITS ∧
    (riscvDimensionEntryBits p+10+257+1) ⌈/⌉ WORD_BITS ≤ 9
  refine ⟨positive _ (by omega), (ceilDiv_le_iff_le_mul (by decide)).mpr ?_,
          positive _ (by omega), (ceilDiv_le_iff_le_mul (by decide)).mpr ?_⟩ <;> unfold WORD_BITS <;> omega

theorem image_bytes : CellImage64.image.byteSize=14248 := by
  rw [Image.byteSize,CellImage64.code_length,CellImage64.data_empty]
  rfl

theorem image_dataBase : dataBase CellImage64.image=2^64 := by
  rw [dataBase,CellImage64.data_empty]
  rfl

theorem layout_bounds (p n : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) :
    fixedSpaceBits p n CellImage64.image 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 ≤ spaceBound ∧
    scratchBytes ≤ (regions p n).scratch.2 ∧
    heap p n+(regions p n).scratch.2 ≤ 2^64 ∧ heap p n+scratchBytes ≤ 2^64 ∧
    outputBase p n+8*n*limbs p ≤ 2^64 := by
  obtain ⟨_,hi,_,ho⟩ := widths p precision
  have inputs := Nat.mul_le_mul (Nat.mul_le_mul small small) hi
  have outputs := Nat.mul_le_mul (Nat.mul_le_mul_left 8 small) ho
  simp only [regions,dimensionRegions,heap,outputBase,riscvDimensionOutputBase,fixedSpaceBits,
    inputBytes,outputBytes,← show limbs p=outputLimbs p 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 from rfl,
    WORD_BITS,image_bytes,spaceBound,DIMENSION_INPUT_BASE,scratchBytes]
  omega

theorem layout (p n : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) :
    DimensionLayoutValid p n CellImage64.image spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 := by
  have h := layout_bounds p n precision small
  exact ⟨by rw [image_bytes];decide,h.1,by rw [image_dataBase];exact h.2.2.1⟩

theorem aligned_valid (address : Nat) (room : address+8 ≤ 2^64) (aligned : address%8=0) :
    accessValid (BitVec.ofNat 64 address) 8=true := by
  have bound : address<2^64 := by omega
  simp only [accessValid,rangeValid,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,MEMORY_BYTES,
    room,aligned,decide_true,Bool.and_self]

theorem output_aligned (p n : Nat) : outputBase p n%8=0 := by
  simp [outputBase,riscvDimensionOutputBase,inputBytes,DIMENSION_INPUT_BASE,Nat.add_mod]

theorem heap_aligned (p n : Nat) : heap p n%8=0 := by
  rw [heap,Nat.mul_assoc]
  simp [Nat.add_mod,output_aligned]

theorem scratch_access (p n : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) :
    CellPorts64.Access CellImage64.image (some (regions p n)) (heap p n) := by
  refine ⟨heap_aligned p n,?_⟩
  intro offset inside aligned
  have bounds := layout_bounds p n precision small
  have room : heap p n+offset+8 ≤ 2^64 := by omega
  have addressBound : heap p n+offset<2^64 := by omega
  have contained : regionContains (regions p n).scratch (heap p n+offset) 8=true := by
    apply decide_eq_true
    change heap p n ≤ heap p n+offset ∧ heap p n+offset+8 ≤ heap p n+(regions p n).scratch.2
    omega
  have valid := aligned_valid (heap p n+offset) room (by have alignment:=heap_aligned p n;omega)
  refine ⟨?_,?_,valid⟩
  all_goals
    simp only [MemoryCopy.allows,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound,MemoryRegions.permits,contained,
      Bool.or_true,Bool.true_or]

theorem output_port (p n j : Nat) (precision : p ≤ 1024) (small : n ≤ 1024) (inside : j<n*limbs p) :
    NormalizedQuotientSafety.ReadWrite CellImage64.image (some (regions p n))
      (BitVec.ofNat 64 (outputBase p n+8*j)) := by
  have room := (layout_bounds p n precision small).2.2.2.2
  rw [Nat.mul_assoc] at room
  have addressBound : outputBase p n+8*j<2^64 := by omega
  have contained : regionContains (regions p n).output (outputBase p n+8*j) 8=true := by
    apply decide_eq_true
    change outputBase p n ≤ outputBase p n+8*j ∧ outputBase p n+8*j+8 ≤ outputBase p n+8*n*limbs p
    rw [Nat.mul_assoc]
    omega
  have valid := aligned_valid (outputBase p n+8*j) (by omega) (by simp [output_aligned,Nat.add_mod])
  refine ⟨?_,?_,valid⟩
  all_goals
    simp only [MemoryCopy.allows,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addressBound,MemoryRegions.permits,contained,
      Bool.or_true,Bool.true_or]

end HermiteSVP.Lll.CellAbi64
