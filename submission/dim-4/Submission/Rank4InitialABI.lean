import Submission.Rank4Swap
import InputLayout
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64)
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def initState {p k : Nat} (B0 : Basis k) : State :=
  riscvDimensionInitial p image B0 S A B
def initRegions (p k : Nat) := dimensionRegions p k image S A B
def initBase (p k : Nat) : Word := BitVec.ofNat 64 (initRegions p k).scratch.1

def inputAddr (k i j : Nat) : Word :=
  BitVec.ofNat 64 (DIMENSION_INPUT_BASE+8*(k*i+j+1))

def padEntry {k : Nat} (B0 : Basis k) (i j : Nat) : Int :=
  if h : i<k ∧ j<k then B0 ⟨i,h.1⟩ ⟨j,h.2⟩ else 0

def padColumn {k : Nat} (B0 : Basis k) (j : Nat) : Vec4 :=
  (padEntry B0 0 j,padEntry B0 1 j,padEntry B0 2 j,padEntry B0 3 j)

theorem input_limbs4 {p : Nat} (hp0 : 1≤p) (hp : p≤4) : inputLimbs p=1 := by interval_cases p <;> decide
theorem output_limbs4 {p : Nat} (hp0 : 1≤p) (hp : p≤4) : outputLimbs p A B=1 := by interval_cases p <;> decide
theorem entry_bits4 {p : Nat} (hp0 : 1≤p) (hp : p≤4) : riscvDimensionEntryBits p=17 := by interval_cases p <;> decide

theorem init_region_base {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4) :
    (initRegions p k).scratch.1 = DIMENSION_INPUT_BASE+8*(1+k*k)+8*k := by
  simp [initRegions,dimensionRegions,riscvDimensionOutputBase,inputBytes,outputBytes,
    input_limbs4 (by omega : 1≤p) hp,output_limbs4 (by omega : 1≤p) hp]

theorem inputAddr_toNat {k i j : Nat} (hk : k≤4) (hi : i<k) (hj : j<k) :
    (inputAddr k i j).toNat=DIMENSION_INPUT_BASE+8*(k*i+j+1) := by
  have hh : k*i≤16 := Nat.mul_le_mul hk (by omega : i≤4)
  unfold inputAddr
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  unfold DIMENSION_INPUT_BASE
  omega

theorem initial_entry_mem4 {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (i j : Nat) (hi : i<k) (hj : j<k) :
    (initState (p:=p) B0).getMem (inputAddr k i j)=W64 (padEntry B0 i j) := by
  have iw := input_limbs4 (by omega : 1≤p) hp
  have limb := dimensionInitial_limb (by omega : p≤1024) hkp image B0 S A B ⟨i,hi⟩ ⟨j,hj⟩ 0 (by omega)
  simpa only [initState,inputAddr,padEntry,hi,hj,and_self,dif_pos,iw,Nat.mul_one,Nat.add_zero,signedLimb] using limb

theorem input_readable4 {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    {i j : Nat} (hi : i<k) (hj : j<k) :
    (initRegions p k).permits image (inputAddr k i j).toNat 8 false=true ∧
      accessValid (inputAddr k i j) 8=true := by
  have hidx : k*i+j<k*k := by
    have hh := Nat.mul_le_mul_left k (show i+1≤k by omega)
    rw [Nat.mul_succ] at hh
    omega
  have hh : k*k≤16 := Nat.mul_le_mul (by omega : k≤4) (by omega : k≤4)
  have he := inputAddr_toNat (by omega : k≤4) hi hj
  constructor
  · rw [he]
    have hcont : regionContains (DIMENSION_INPUT_BASE,inputBytes p k)
        (DIMENSION_INPUT_BASE+8*(k*i+j+1)) 8=true := by
      simp only [regionContains,inputBytes,input_limbs4 (by omega : 1≤p) hp,Nat.mul_one,decide_eq_true_eq]
      omega
    simp [initRegions,MemoryRegions.permits,dimensionRegions,hcont]
  · unfold accessValid rangeValid MEMORY_BYTES
    rw [he]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    unfold DIMENSION_INPUT_BASE
    omega

theorem initial_input_scratch_ne {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    {i j o : Nat} (hi : i<k) (hj : j<k) (ho : o<464) :
    inputAddr k i j≠workAddr (initBase p k) o := by
  intro eq
  have hh : k*i+j<k*k := by
    have h := Nat.mul_le_mul_left k (show i+1≤k by omega)
    rw [Nat.mul_succ] at h; omega
  have hs : k*k≤16 := Nat.mul_le_mul (by omega : k≤4) (by omega : k≤4)
  have e := congrArg BitVec.toNat eq
  have hb := init_region_base hk hkp hp
  have hb' : (initRegions p k).scratch.1+o<2^64 := by rw [hb]; unfold DIMENSION_INPUT_BASE; omega
  change (inputAddr k i j).toNat=(workAddr (BitVec.ofNat 64 (initRegions p k).scratch.1) o).toNat at e
  rw [inputAddr_toNat (by omega : k≤4) hi hj,workAddr_numeric _ _ ho hb',hb] at e
  omega

theorem initial_zero_scratch {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) {o : Nat} (ho : o<464) :
    workWord (initState (p:=p) B0) (initBase p k) o=0#64 := by
  have hb := init_region_base hk hkp hp
  have hs : k*k≤16 := Nat.mul_le_mul (by omega : k≤4) (by omega : k≤4)
  have hb' : (initRegions p k).scratch.1+o<2^64 := by rw [hb]; unfold DIMENSION_INPUT_BASE; omega
  have haddr := workAddr_numeric (initRegions p k).scratch.1 o ho hb'
  have hout : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE+8*(1+k*k) := by
    simp [riscvDimensionOutputBase,inputBytes,input_limbs4 (by omega : 1≤p) hp]
  have hnot : ¬(DIMENSION_INPUT_BASE≤(initRegions p k).scratch.1+o ∧
      (initRegions p k).scratch.1+o<riscvDimensionOutputBase p k) := by rw [hb,hout]; omega
  have hdata : ¬dataBase image≤(initRegions p k).scratch.1+o := by
    rw [show dataBase image=2^64 by decide]
    omega
  change (if DIMENSION_INPUT_BASE≤(workAddr (initBase p k) o).toNat ∧
      (workAddr (initBase p k) o).toNat<riscvDimensionOutputBase p k then _ else
      if dataBase image≤(workAddr (initBase p k) o).toNat then _ else 0#64)=0#64
  rw [show (workAddr (initBase p k) o).toNat=(initRegions p k).scratch.1+o from haddr,if_neg hnot,if_neg hdata]

theorem padEntry_bound {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    {B0 : Basis k} (hB : RiscvDimensionInput p B0) (i j : Nat) :
    |padEntry B0 i j|≤131071 := by
  unfold padEntry
  split
  · rename_i h
    have hf := hB.2 ⟨i,h.1⟩ ⟨j,h.2⟩
    rw [entry_bits4 (by omega : 1≤p) hp] at hf
    rw [← Int.natCast_natAbs]
    omega
  · norm_num

theorem padColumn_cap {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    {B0 : Basis k} (hB : RiscvDimensionInput p B0) (j : Nat) :
    norm4 (padColumn B0 j)≤68718428164 := by
  have hs (i : Nat) : (padEntry B0 i j)^2≤131071^2 := by
    have he := abs_le.mp (padEntry_bound hk hkp hp hB i j)
    nlinarith only [mul_nonneg (show 0≤131071-padEntry B0 i j by omega)
      (show 0≤131071+padEntry B0 i j by omega)]
  simp only [padColumn,norm4,dot4]
  nlinarith only [hs 0,hs 1,hs 2,hs 3]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.initial_entry_mem4
#print axioms HermiteSVP.Rank4Research.initial_zero_scratch
#print axioms HermiteSVP.Rank4Research.padColumn_cap
