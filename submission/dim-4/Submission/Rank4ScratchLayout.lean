import Submission.Rank4ScratchBase
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
theorem workAddr_numeric (base off : Nat) (hoff : off<464) (hb : base+off<2^64) :
    (workAddr (BitVec.ofNat 64 base) off).toNat = base+off := by
  unfold workAddr signExtend12
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_signExtend]
  rw [BitVec.toNat_setWidth_of_le (by decide : 12 ≤ 64), BitVec.toNat_ofNat]
  have hm : (BitVec.ofNat 12 off).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
    exact decide_eq_false (by omega)
  rw [hm]
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (by omega : base<2^64), Nat.mod_eq_of_lt (by omega : off<2^12),
    Nat.mod_eq_of_lt hb]

theorem initial_scratch_safe {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) :
    ScratchSafe (dimensionRegions p k image S A B)
      (BitVec.ofNat 64 (dimensionRegions p k image S A B).scratch.1) := by
  have hp0 : 1≤p := by omega
  have hk4 : k≤4 := by omega
  have hin : inputLimbs p = 1 := by interval_cases p <;> decide
  have hout : outputLimbs p A B = 1 := by interval_cases p <;> decide
  have hsquare : k*k ≤ 16 := Nat.mul_le_mul hk4 hk4
  let r := dimensionRegions p k image S A B
  have hbase : r.scratch.1 = 0x200000 + 8*(1+k*k) + 8*k := by
    simp [r,dimensionRegions,riscvDimensionOutputBase,inputBytes,outputBytes,hin,hout,DIMENSION_INPUT_BASE]
  have hb : r.scratch.1 + 464 < 2^64 := by rw [hbase]; omega
  have hal : r.scratch.1 % 8 = 0 := by rw [hbase]; omega
  have hsizeE : r.scratch.2 = (31328-(33*64+8*(3020+8*(1+k*k)+8*k)))/8 := by
    simp [r,dimensionRegions,fixedSpaceBits,inputBytes,outputBytes,hin,hout,image_size,S,WORD_BITS]
  have hsize : 464 ≤ r.scratch.2 := by rw [hsizeE]; omega
  intro i
  have hi := i.isLt
  have he := workAddr_numeric r.scratch.1 (8*i.val) (by omega) (by omega)
  dsimp only
  change accessValid (workAddr (BitVec.ofNat 64 r.scratch.1) (8*i.val)) 8 = true ∧
    r.permits image (workAddr (BitVec.ofNat 64 r.scratch.1) (8*i.val)).toNat 8 false = true ∧
    r.permits image (workAddr (BitVec.ofNat 64 r.scratch.1) (8*i.val)).toNat 8 true = true
  have hc : regionContains r.scratch (r.scratch.1+8*i.val) 8 = true := by
    unfold regionContains
    exact decide_eq_true (by omega)
  refine ⟨?_,?_,?_⟩
  · unfold accessValid rangeValid MEMORY_BYTES; rw [he]; simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  · rw [he]; simp [MemoryRegions.permits,hc]
  · rw [he]; simp [MemoryRegions.permits,hc]

theorem initial_scratch_base {p k : Nat} (basis : Basis k) :
    (riscvDimensionInitial p image basis S A B).getReg .x15 =
      BitVec.ofNat 64 (dimensionRegions p k image S A B).scratch.1 := rfl


end HermiteSVP.Rank4Research
