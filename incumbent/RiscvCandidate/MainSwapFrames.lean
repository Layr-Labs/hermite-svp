import RiscvCandidate.MainSwapSpec
import RiscvCandidate.MainSwapLaterLoop

namespace HermiteSVP.RiscvCandidate.MainSwap

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def PivotClean (k slot : Nat) : Prop := slot∉[273,274,256,280,281,192+k,210+k]

theorem pivotClean_low (k slot : Nat) (small : slot<128) : PivotClean k slot := by
  simp [PivotClean]; omega
theorem pivotClean_determinant (k j : Nat) (hj : j≤8) (different : j≠k) :
    PivotClean k (192+j) := by simp [PivotClean]; omega
theorem pivotClean_constant (k slot : Nat) (hk : k<8) (large : 282 ≤ slot) :
    PivotClean k slot := by simp [PivotClean]; omega

theorem basisClean_large (n k slot : Nat) (hn : n≤8) (hk : k<8)
    (large : 64 ≤ slot) (different : slot≠265) :
    MainSwapRows.Untouched .basis k n slot := by
  refine ⟨different,?_⟩
  intro c hc
  simp only [MainSwapRows.rowSlot,MainSwapRows.offset,Nat.zero_add]
  omega

theorem prefixClean_large (k slot : Nat) (hk : k<8)
    (large : 128 ≤ slot) (different : slot≠265) :
    MainSwapRows.Untouched .coefficients k (k-1) slot := by
  refine ⟨different,?_⟩
  intro c hc
  simp only [MainSwapRows.rowSlot,MainSwapRows.offset]
  omega

theorem prefixClean_basis (k slot : Nat) (small : slot<64) :
    MainSwapRows.Untouched .coefficients k (k-1) slot := by
  refine ⟨by omega,?_⟩
  intro c hc
  simp only [MainSwapRows.rowSlot,MainSwapRows.offset]
  omega

theorem prefixClean_later (k r c : Nat) (hk : k<8) (hr : r<8) (later : k<r) (hc : c<8) :
    MainSwapRows.Untouched .coefficients k (k-1) (64+8*r+c) := by
  refine ⟨by omega,?_⟩
  intro j hj
  simp only [MainSwapRows.rowSlot,MainSwapRows.offset]
  omega

theorem laterClean_basis (n k slot : Nat) (small : slot<64) :
    MainSwapLater.Untouched k n slot := by
  refine ⟨?_,?_⟩
  · simp [MainSwapLater.temporaryIndices]; omega
  · intro r lower upper; omega

theorem laterClean_lowRow (n k r c : Nat) (hk : k<8) (before : r≤k) (hc : c<8) :
    MainSwapLater.Untouched k n (64+8*r+c) := by
  refine ⟨?_,?_⟩
  · simp [MainSwapLater.temporaryIndices]; omega
  · intro i lower upper; omega

theorem laterClean_large (n k slot : Nat) (hn : n≤8) (hk : k<8)
    (large : 128 ≤ slot) (temporary : slot∉MainSwapLater.temporaryIndices) :
    MainSwapLater.Untouched k n slot := by
  refine ⟨temporary,?_⟩
  intro r lower upper; omega

theorem clean_of_unaffected (n k slot : Nat) (small : slot<256) (outside : ¬Affected n k slot) :
    PivotClean k slot ∧ MainSwapRows.Untouched .basis k n slot ∧
      MainSwapRows.Untouched .coefficients k (k-1) slot ∧ MainSwapLater.Untouched k n slot := by
  have pivot : slot≠192+k := fun equal => outside (Or.inl (Or.inl equal))
  have square : slot≠210+k := fun equal => outside (Or.inl (Or.inr equal))
  refine ⟨?_,⟨by omega,?_⟩,⟨by omega,?_⟩,⟨?_,?_⟩⟩
  · simp [PivotClean]; omega
  · intro c hc
    simp only [MainSwapRows.rowSlot,MainSwapRows.offset,Nat.zero_add]
    exact ⟨fun equal => outside (Or.inr (Or.inl ⟨c,hc,Or.inl equal⟩)),
      fun equal => outside (Or.inr (Or.inl ⟨c,hc,Or.inr equal⟩))⟩
  · intro c hc
    simp only [MainSwapRows.rowSlot,MainSwapRows.offset]
    exact ⟨fun equal => outside (Or.inr (Or.inr (Or.inl ⟨c,hc,Or.inl equal⟩))),
      fun equal => outside (Or.inr (Or.inr (Or.inl ⟨c,hc,Or.inr equal⟩)))⟩
  · simp [MainSwapLater.temporaryIndices]; omega
  · intro r lower upper
    exact ⟨fun equal => outside (Or.inr (Or.inr (Or.inr ⟨r,lower,upper,Or.inl equal⟩))),
      fun equal => outside (Or.inr (Or.inr (Or.inr ⟨r,lower,upper,Or.inr equal⟩)))⟩

theorem clean_constants (n k slot : Nat) (hn : n≤8) (hk : k<8) (large : 282 ≤ slot) :
    PivotClean k slot ∧ MainSwapRows.Untouched .basis k n slot ∧
      MainSwapRows.Untouched .coefficients k (k-1) slot ∧ MainSwapLater.Untouched k n slot := by
  refine ⟨pivotClean_constant k slot hk large,basisClean_large n k slot hn hk (by omega) (by omega),
    prefixClean_large k slot hk (by omega) (by omega),?_⟩
  exact laterClean_large n k slot hn hk (by omega) (by simp [MainSwapLater.temporaryIndices]; omega)

theorem rows_control (state : State) (n k : Nat) (control : MainLovasz.Control state k)
    (dimension : state.getReg .x18=BitVec.ofNat 64 n) :
    MainSwapRows.Control state n k (state.getReg .x21).toNat :=
  ⟨control,dimension,by simp⟩

end HermiteSVP.RiscvCandidate.MainSwap
