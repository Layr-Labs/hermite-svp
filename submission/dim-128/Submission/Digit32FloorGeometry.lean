import Submission.NormalizedCore

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.Digit32FloorGeometry
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32MemorySplice

def bytes : Nat := 432537744
def address (heap offset : Nat) : Word := BitVec.ofNat 64 (heap+offset)
def u (heap : Nat) : Word := address heap 128
def v (heap : Nat) : Word := address heap 144179336
def q (heap : Nat) : Word := address heap 288358536
def control (heap index : Nat) : Word := address heap (8*index)

structure Fits (heap : Nat) : Prop where
  space : heap+bytes≤2^64
  aligned : heap%8=0

theorem at_nat {heap offset : Nat} (fits : Fits heap) (inside : offset<bytes) :
    (address heap offset).toNat=heap+offset := by
  have bound : heap+offset<2^64 := by have h := fits.space;omega
  exact Nat.mod_eq_of_lt bound
theorem offset_at (heap offset i : Nat) : atOffset (address heap offset) i=address heap (offset+8*i) := by
  unfold atOffset address
  rw [← BitVec.ofNat_add,Nat.add_assoc]
theorem at_apart {heap left right : Nat} (fits : Fits heap)
    (leftInside : left<bytes) (rightInside : right<bytes) (apart : left≠right) :
    address heap left≠address heap right := by
  intro same
  have equal := congrArg BitVec.toNat same
  rw [at_nat fits leftInside,at_nat fits rightInside] at equal
  omega

theorem layout {heap n m : Nat} (fits : Fits heap) (positive : 0<m)
    (ordered : m≤n) (capacity : n≤18022400) :
    NormalizedBufferInvariant.Layout (u heap) (v heap) (q heap) m (n-m+1) := by
  have usize : m+(n-m+1)=n+1 := by omega
  refine ⟨positive,by omega,?_,?_,?_,?_,?_,?_⟩
  · rw [u,at_nat fits (by decide),usize]
    have space := fits.space
    unfold bytes at space
    omega
  · rw [v,at_nat fits (by decide)]
    have space := fits.space
    unfold bytes at space
    omega
  · rw [q,at_nat fits (by decide)]
    have space := fits.space
    unfold bytes at space
    omega
  · intro i hi j hj
    rw [u,v,offset_at,offset_at]
    apply at_apart fits <;> (try unfold bytes) <;> omega
  · intro i hi j hj
    rw [q,u,offset_at,offset_at]
    apply at_apart fits <;> (try unfold bytes) <;> omega
  · intro i hi j hj
    rw [q,v,offset_at,offset_at]
    apply at_apart fits <;> (try unfold bytes) <;> omega

/-- Read and write permissions for the aligned words in the entire scratch area. -/
def Access (whole : Image) (regions : Option MemoryRegions) (heap : Nat) : Prop :=
  ∀ offset, offset+8≤bytes → offset%8=0 →
    NormalizedQuotientSafety.ReadWrite whole regions (address heap offset)

theorem buffers {whole : Image} {regions : Option MemoryRegions} {heap n m : Nat}
    (access : Access whole regions heap) (positive : 0<m) (ordered : m≤n) (capacity : n≤18022400) :
    NormalizedQuotientSafety.Buffers whole regions (u heap) (v heap) (q heap) m (n-m+1) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [u,offset_at]
    exact access _ (by unfold bytes;omega) (by omega)
  · intro i hi
    rw [v,offset_at]
    have h := access (144179336+8*i) (by unfold bytes;omega) (by omega)
    exact ⟨h.1,h.2.2⟩
  · intro i hi
    rw [q,offset_at]
    exact access _ (by unfold bytes;omega) (by omega)

theorem control_access {whole : Image} {regions : Option MemoryRegions} {heap index : Nat}
    (access : Access whole regions heap) (inside : index<16) :
    NormalizedQuotientSafety.ReadWrite whole regions (control heap index) :=
  access _ (by unfold bytes;omega) (by omega)

theorem control_u {heap index i : Nat} (fits : Fits heap) (indexBound : index<16) (digitBound : i<18022401) :
    control heap index≠atOffset (u heap) i := by
  rw [control,u,offset_at]
  apply at_apart fits <;> (try unfold bytes) <;> omega
theorem control_v {heap index i : Nat} (fits : Fits heap) (indexBound : index<16) (digitBound : i<18022400) :
    control heap index≠atOffset (v heap) i := by
  rw [control,v,offset_at]
  apply at_apart fits <;> (try unfold bytes) <;> omega
theorem control_q {heap index i : Nat} (fits : Fits heap) (indexBound : index<16) (digitBound : i<18022401) :
    control heap index≠atOffset (q heap) i := by
  rw [control,q,offset_at]
  apply at_apart fits <;> (try unfold bytes) <;> omega
theorem controls_apart {heap i j : Nat} (fits : Fits heap) (ib : i<16) (jb : j<16) (apart : i≠j) :
    control heap i≠control heap j := by
  unfold control
  apply at_apart fits <;> (try unfold bytes) <;> omega

def OutsideScratch (heap : Nat) (pointer : Word) (count : Nat) : Prop :=
  ∀ i<count, (atOffset pointer i).toNat<heap ∨ heap+bytes≤(atOffset pointer i).toNat

theorem outside_apart {heap offset : Nat} {pointer : Word} {count i : Nat}
    (fits : Fits heap) (outside : OutsideScratch heap pointer count)
    (inside : offset<bytes) (index : i<count) : address heap offset≠atOffset pointer i := by
  intro same
  have value := congrArg BitVec.toNat same
  rw [at_nat fits inside] at value
  have separated := outside i index
  omega

theorem separate_array {heap offset width : Nat} {pointer : Word} {count : Nat}
    (fits : Fits heap) (outside : OutsideScratch heap pointer count)
    (extent : offset+8*width≤bytes) (positive : 0<width) (countBound : count≤width) :
    Digit32Loop.Separate (address heap offset) pointer count := by
  intro i hi j hj
  change atOffset (address heap offset) i≠atOffset pointer j
  rw [offset_at]
  exact outside_apart fits outside (by omega) hj

theorem outside_u {heap : Nat} {pointer : Word} {count i j : Nat}
    (fits : Fits heap) (outside : OutsideScratch heap pointer count) (iBound : i<18022401) (jBound : j<count) :
    atOffset (u heap) i≠atOffset pointer j := by
  rw [u,offset_at]
  exact outside_apart fits outside (by unfold bytes;omega) jBound
theorem outside_v {heap : Nat} {pointer : Word} {count i j : Nat}
    (fits : Fits heap) (outside : OutsideScratch heap pointer count) (iBound : i<18022400) (jBound : j<count) :
    atOffset (v heap) i≠atOffset pointer j := by
  rw [v,offset_at]
  exact outside_apart fits outside (by unfold bytes;omega) jBound
theorem outside_q {heap : Nat} {pointer : Word} {count i j : Nat}
    (fits : Fits heap) (outside : OutsideScratch heap pointer count) (iBound : i<18022401) (jBound : j<count) :
    atOffset (q heap) i≠atOffset pointer j := by
  rw [q,offset_at]
  exact outside_apart fits outside (by unfold bytes;omega) jBound
theorem outside_control {heap : Nat} {pointer : Word} {count index j : Nat}
    (fits : Fits heap) (outside : OutsideScratch heap pointer count) (indexBound : index<16) (jBound : j<count) :
    control heap index≠atOffset pointer j :=
  outside_apart fits outside (by unfold bytes;omega) jBound

end HermiteSVP.Lll.Digit32FloorGeometry
