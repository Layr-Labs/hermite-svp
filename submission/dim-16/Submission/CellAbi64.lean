import Submission.CellAbi64Ports
import Submission.TargetBounds

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64

abbrev initial {n : Nat} (p : Nat) (basis : Basis n) : State :=
  riscvDimensionInitial p CellImage64.image basis spaceBound 3278560231 1059990848

theorem initial_pc {n : Nat} (p : Nat) (basis : Basis n) : (initial p basis).pc=pcAt 0 := rfl

theorem initial_heap {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 16) :
    (initial p basis).getReg .x15=BitVec.ofNat 64 (heap n) := by
  change BitVec.ofNat 64 (dimensionRegions p n CellImage64.image spaceBound 3278560231 1059990848).scratch.1=_
  rw [regions_eq p n small]
  rfl

theorem initial_source {n : Nat} (p : Nat) (basis : Basis n) :
    (initial p basis).getReg .x10=BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl

theorem initial_destination {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 16) :
    (initial p basis).getReg .x11=BitVec.ofNat 64 (outputBase n) := by
  change BitVec.ofNat 64 (riscvDimensionOutputBase p n)=_
  rw [output_base p n small]

theorem initial_dimension {n : Nat} (p : Nat) (basis : Basis n) :
    (initial p basis).getReg .x12=BitVec.ofNat 64 n := rfl

theorem input_word {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 16) (dimension : n ≤ p) (i j : Fin n) :
    (initial p basis).getMem (inputAddress DIMENSION_INPUT_BASE n i.val j.val)=BitVec.ofInt 64 ((LLLInputBasis.fromBasis basis).row i)[j] := by
  have read := dimensionInitial_limb (by omega : p ≤ 1024) dimension CellImage64.image basis
    spaceBound 3278560231 1059990848 j i 0 (by rw [input_limbs p small];decide)
  rw [input_limbs p small,Nat.mul_one,Nat.add_zero] at read
  simpa only [initial,inputAddress,LLLInputBasis.entry_fromBasis,signedLimb,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using read

theorem entry_bound {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 16)
    (eligible : RiscvDimensionInput p basis) (i j : Fin n) :
    |((LLLInputBasis.fromBasis basis).row i)[j]|<(2:Int)^32 := by
  have bounded := TargetBounds.fromBasis_entries small basis eligible i j
  rw [←Int.natCast_natAbs]
  exact_mod_cast bounded.trans (by decide)

theorem input_data {n : Nat} (p : Nat) (basis : Basis n) (positive : 0<n) (small : p ≤ 16) (dimension : n ≤ p)
    (eligible : RiscvDimensionInput p basis) :
    CellStartup64.Data (some (regions n)) (initial p basis) (heap n) DIMENSION_INPUT_BASE n := by
  have cutoff : n ≤ 16 := by omega
  have small64 : p ≤ 16 := by omega
  refine ⟨initial_pc p basis,initial_heap p basis small64,initial_source p basis,initial_dimension p basis,
    positive,cutoff,(layout_bounds n cutoff).2.2.2.1,scratch_access n cutoff,
    fun i hi j hj => input_port n i j cutoff hi hj,fun i hi j hj => input_external n i j cutoff hi hj,?_⟩
  intro i hi j hj
  rw [input_word p basis small64 dimension ⟨i,hi⟩ ⟨j,hj⟩]
  exact encoded_small _ (entry_bound p basis small eligible ⟨i,hi⟩ ⟨j,hj⟩)

theorem loaded_stores {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 16) (dimension : n ≤ p)
    (eligible : RiscvDimensionInput p basis) :
    Initializer64.StoresBasis (CellPlan64.project (CellStartup64.loadedValues (initial p basis) DIMENSION_INPUT_BASE n))
      (LLLInputBasis.fromBasis basis) :=
  CellStartup64.loaded_stores (initial p basis) DIMENSION_INPUT_BASE (by omega) _
    (input_word p basis (by omega) dimension) (entry_bound p basis small eligible)

theorem output_decode (p n : Nat) (small : p ≤ 16) (state : State) (i : Fin n) :
    riscvDimensionOutput p n 3278560231 1059990848 state i=(state.getMem (outputAddress (outputBase n) i.val)).toInt := by
  rw [riscvDimensionOutput,output_limbs p small]
  rw [output_base p n small]
  simp only [decodeSigned,Nat.mul_one,Nat.add_zero,outputAddress]

end HermiteSVP.Lll.CellAbi64
