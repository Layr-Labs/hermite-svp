import Submission.Rank4DispatchStart
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def outputBase (p k : Nat) : Word := BitVec.ofNat 64 (riscvDimensionOutputBase p k)
def outputAddr (p k i : Nat) : Word := BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8*i)

theorem output_base_numeric {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) :
    riscvDimensionOutputBase p k=DIMENSION_INPUT_BASE+8*(1+k*k) := by
  simp [riscvDimensionOutputBase,inputBytes,input_limbs4 (by omega : 1≤p) hp]

theorem output_addr_bound {p k i : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (hi : i≤k) : riscvDimensionOutputBase p k + 8*i < 2^64 := by
  have hh : k*k≤16 := Nat.mul_le_mul (by omega : k≤4) (by omega : k≤4)
  rw [output_base_numeric hk hkp hp]; unfold DIMENSION_INPUT_BASE; omega

theorem output_addr_numeric {p k i : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (hi : i≤k) : (outputAddr p k i).toNat = riscvDimensionOutputBase p k + 8*i := by
  unfold outputAddr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output_addr_bound hk hkp hp hi)]

theorem output_addr_eq {p k i : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) (hi : i≤k) :
    workAddr (outputBase p k) (8*i)=outputAddr p k i := by
  apply BitVec.eq_of_toNat_eq
  rw [output_addr_numeric hk hkp hp hi]
  unfold outputBase
  exact workAddr_numeric _ _ (by omega) (output_addr_bound hk hkp hp hi)

theorem output_addr_advance (p k i : Nat) : outputAddr p k i+8#64=outputAddr p k (i+1) := by
  unfold outputAddr
  change BitVec.ofNat 64 (riscvDimensionOutputBase p k+8*i)+BitVec.ofNat 64 8 =
    BitVec.ofNat 64 (riscvDimensionOutputBase p k+8*(i+1))
  rw [← BitVec.ofNat_add]
  congr 1

theorem output_store_ok4 {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (i : Nat) (hi : i<k) :
    (initRegions p k).permits image (outputAddr p k i).toNat 8 true=true ∧
    accessValid (outputAddr p k i) 8=true := by
  have ow := output_limbs4 (by omega : 1≤p) hp
  have hnum := output_addr_numeric hk hkp hp (by omega : i≤k)
  have hh : k*k≤16 := Nat.mul_le_mul (by omega : k≤4) (by omega : k≤4)
  constructor
  · rw [hnum]
    have hcont : regionContains (riscvDimensionOutputBase p k,outputBytes p k A B)
        (riscvDimensionOutputBase p k+8*i) 8=true := by
      simp only [regionContains,outputBytes,ow,Nat.mul_one,decide_eq_true_eq]
      omega
    simp [initRegions,MemoryRegions.permits,dimensionRegions,hcont]
  · unfold accessValid rangeValid MEMORY_BYTES
    rw [hnum,output_base_numeric hk hkp hp]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    unfold DIMENSION_INPUT_BASE
    omega

theorem output_scratch_ne {p k i o : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (hi : i<k) (ho : o<464) :
    workAddr (initBase p k) o≠outputAddr p k i := by
  intro he
  have e := congrArg BitVec.toNat he
  have hs : k*k≤16 := Nat.mul_le_mul (by omega : k≤4) (by omega : k≤4)
  have hb : (initRegions p k).scratch.1+o<2^64 := by
    rw [init_region_base hk hkp hp]; unfold DIMENSION_INPUT_BASE; omega
  change (workAddr (BitVec.ofNat 64 (initRegions p k).scratch.1) o).toNat=(outputAddr p k i).toNat at e
  rw [workAddr_numeric _ _ ho hb,output_addr_numeric hk hkp hp (by omega),
    init_region_base hk hkp hp,output_base_numeric hk hkp hp] at e
  omega

theorem decode_output4 {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (s : State) (i : Fin k) :
    riscvDimensionOutput p k A B s i=(s.getMem (outputAddr p k i.val)).toInt := by
  unfold riscvDimensionOutput
  rw [output_limbs4 (by omega : 1≤p) hp]
  simp only [decodeSigned,Nat.mul_one,Nat.add_zero,outputAddr]

theorem decode_output4_exact {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (s : State) (i : Fin k) (val : Int) (hfit : Fits64 val)
    (hmem : s.getMem (outputAddr p k i.val)=W64 val) :
    riscvDimensionOutput p k A B s i=val := by
  rw [decode_output4 hk hkp hp,hmem,toInt_W64 hfit]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.output_store_ok4
#print axioms HermiteSVP.Rank4Research.decode_output4_exact
