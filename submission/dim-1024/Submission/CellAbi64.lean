import Submission.CellAbi64Ports
import Submission.TargetBounds

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace HermiteSVP.Lll.CellAbi64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64

abbrev initial {n : Nat} (p : Nat) (basis : Basis n) : State :=
  riscvDimensionInitial p CellImage64.image basis spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1

theorem initial_pc {n : Nat} (p : Nat) (basis : Basis n) : (initial p basis).pc=pcAt 0 := rfl

theorem initial_heap {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 1024) :
    (initial p basis).getReg .x15=BitVec.ofNat 64 (heap p n) := rfl

theorem initial_source {n : Nat} (p : Nat) (basis : Basis n) :
    (initial p basis).getReg .x10=BitVec.ofNat 64 DIMENSION_INPUT_BASE := rfl

theorem initial_destination {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 1024) :
    (initial p basis).getReg .x11=BitVec.ofNat 64 (outputBase p n) := rfl

theorem initial_dimension {n : Nat} (p : Nat) (basis : Basis n) :
    (initial p basis).getReg .x12=BitVec.ofNat 64 n := rfl

theorem input_data {n : Nat} (p : Nat) (basis : Basis n) (positive : 0<n) (small : p ≤ 1024)
    (dimension : n ≤ p) (_eligible : RiscvDimensionInput p basis) :
    CellStartup64.Data (some (regions p n)) (initial p basis) (heap p n) DIMENSION_INPUT_BASE n (inputLimbs p) := by
  have cutoff := dimension.trans small
  have width := widths p small
  refine ⟨initial_pc p basis,initial_heap p basis small,initial_source p basis,initial_dimension p basis,
    positive,cutoff,(layout_bounds p n small cutoff).2.2.2.1,scratch_access p n small cutoff,
    width.1,width.2.1,?_,?_,fun i hi j hj k hk => (input_ports p n i j k small cutoff hi hj hk).1,
    fun i hi j hj k hk => (input_ports p n i j k small cutoff hi hj hk).2⟩
  · rw [← base_eq,heap]
    exact Nat.le_add_right _ _
  · rw [← base_eq]
    exact initial_destination p basis small

theorem loaded_stores {n : Nat} (p : Nat) (basis : Basis n) (small : p ≤ 1024) (dimension : n ≤ p)
    (eligible : RiscvDimensionInput p basis) :
    Initializer64.StoresBasis (CellPlan64.project (CellStartup64.loadedValues (initial p basis)
      DIMENSION_INPUT_BASE n (inputLimbs p))) (LLLInputBasis.fromBasis basis) := by
  refine inputRows_encoded_stores (initial p basis) DIMENSION_INPUT_BASE (inputLimbs p)
    CellStartup64.initialValues (dimension.trans small) _ ?_ (widths p small).1 ?_
  · intro i j k hk
    have read := dimensionInitial_limb (by omega : p ≤ 1024) dimension CellImage64.image basis
      spaceBound 115792089237316195423570985008687907853269984665640564039457584007913129639936 1 j i k hk
    simpa only [initial,inputWideAddress,LLLInputBasis.entry_fromBasis,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using read
  · intro i j
    rw [LLLInputBasis.entry_fromBasis]
    have width : riscvDimensionEntryBits p+1 ≤ 64*inputLimbs p :=
      (gc_mul_ceilDiv (by decide : 0<WORD_BITS)).le_u_l _
    have value := (eligible.2 j i).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
      (show riscvDimensionEntryBits p ≤ 64*inputLimbs p-1 by omega))
    have ab : |basis j i| < (2:Int)^(64*inputLimbs p-1) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast value
    exact ⟨(abs_lt.mp ab).1.le,(abs_lt.mp ab).2⟩

end HermiteSVP.Lll.CellAbi64
