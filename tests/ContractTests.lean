import Challenge

/-! Kernel-checked regressions for the lattice contract and the RISC-V interface. -/

namespace HermiteSVP.Tests

private def skew : Basis 2 := !![7, 8; 6, 7]

/-! This determinant-one basis has long supplied columns. Subtracting its first
column from its second gives a valid vector exactly at the stated length bound. -/

example : skew.det = 1 := by
  norm_num [skew, Matrix.det_fin_two]

example : EntriesFit 4 skew := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [skew]

example : ¬ EntriesFit 3 skew := by
  intro h
  have boundary := h 0 1
  norm_num [skew] at boundary

example : ShortVector skew ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have mismatch := congrFun h 0
    norm_num at mismatch
  · refine ⟨![-1, 1], ?_⟩
    intro i
    fin_cases i <;> norm_num [skew, Fin.sum_univ_two]
  · norm_num [LengthBound, squaredNorm, skew, Matrix.det_fin_two, Fin.sum_univ_two]

example : ¬ LengthBound skew ![7, 6] := by
  norm_num [LengthBound, squaredNorm, skew, Matrix.det_fin_two, Fin.sum_univ_two]

/-! Nonzeroness and lattice membership remain separate requirements; the
integer length inequality alone accepts zero and some non-lattice vectors. -/

example : LengthBound (1 : Basis 2) 0 ∧ ¬ ShortVector (1 : Basis 2) 0 := by
  simp [LengthBound, squaredNorm, ShortVector]

example : ¬ InLattice (2 • (1 : Basis 1)) ![1] := by
  rintro ⟨coefficients, h⟩
  have h0 := h 0
  norm_num [Fin.sum_univ_one] at h0
  omega

/-! Every supported dimension admits a full-rank input. -/

example (n : Nat) (hn : 0 < n) (hmax : n ≤ riscvMaxDimension) :
    RiscvInput (1 : Basis n) := by
  refine ⟨hn, hmax, by simp, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    norm_num [riscvEntryBits]
  · simp [hij, riscvEntryBits]

/-! Finite input domain and RV64 byte interface. -/

example : RiscvInput skew := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · norm_num [skew, Matrix.det_fin_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [skew, riscvEntryBits]

example : ¬ RiscvInput (1 : Basis 9) := by
  intro h
  have dimensionBound := h.2.1
  norm_num [riscvMaxDimension] at dimensionBound

example : ¬ RiscvInput (fun _ _ => 65536 : Basis 1) := by
  intro h
  have boundary := h.2.2.2 0 0
  norm_num [riscvEntryBits] at boundary

example : (riscvInputWords skew)[0]? = some (BitVec.ofNat 64 2) ∧
    (riscvInputWords skew)[1]? = some (BitVec.ofInt 64 7) ∧
    (riscvInputWords skew)[2]? = some (BitVec.ofInt 64 8) ∧
    (riscvInputWords skew)[3]? = some (BitVec.ofInt 64 6) := by
  decide

example : riscvInputByte (-2 : Basis 1) 8 = 254 ∧
    riscvInputByte (-2 : Basis 1) 15 = 255 := by
  decide

example : (BitVec.ofInt 64 (-65535)).toInt = -65535 ∧
    (BitVec.ofInt 64 65535).toInt = 65535 := by
  decide

private def rvHaltImage : Riscv.Image :=
  { code := [0x00100293, 0x00000513, 0x00000073], data := [] }

/-! These reads check the actual machine memory, rather than only the encoder.
Input is loaded, output starts at zero, and the advertised registers match it. -/
example :
    (Riscv.readBuffer (riscvInitial rvHaltImage (-2 : Basis 1)) riscvInputBase 8).toNat = 1 ∧
    (Riscv.readBuffer (riscvInitial rvHaltImage (-2 : Basis 1)) (riscvInputBase + 8) 8).toInt = -2 ∧
    (riscvOutput (riscvInitial rvHaltImage (-2 : Basis 1)) : Vector 1) 0 = 0 := by
  decide

example :
    (riscvInitial rvHaltImage skew).getReg .x10 = BitVec.ofNat 64 riscvInputBase ∧
    (riscvInitial rvHaltImage skew).getReg .x11 = BitVec.ofNat 64 riscvOutputBase ∧
    (riscvInitial rvHaltImage skew).getReg .x12 = 2 := by
  decide

/-- Successful HALT with a zero output fails the lattice task. -/
example : ¬ RiscvSolvesWithin rvHaltImage 3 := by
  intro h
  have hinput : RiscvInput (1 : Basis 1) := by
    refine ⟨by decide, by decide, by simp, ?_⟩
    intro i j
    fin_cases i
    fin_cases j
    norm_num [riscvEntryBits]
  have hnonzero := (h 1 1 hinput).2.1.1
  apply hnonzero
  funext i
  fin_cases i
  decide

end HermiteSVP.Tests
