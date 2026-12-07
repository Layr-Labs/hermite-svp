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

/-! On this lattice the unscaled radius is 4. Both fractional endpoints below
are attained exactly. Tightening either multiplier must reject that vector. -/
private def diagonalEight : Basis 2 := !![1, 0; 0, -8]

example : ScaledLengthBound 3 4 diagonalEight ![3, 0] ∧
    ¬ ScaledLengthBound 2 3 diagonalEight ![3, 0] := by
  norm_num [ScaledLengthBound, squaredNorm, diagonalEight, Matrix.det_fin_two, Fin.sum_univ_two]

example : ScaledLengthBound 3 2 diagonalEight ![6, 0] ∧
    ¬ ScaledLengthBound 1 1 diagonalEight ![6, 0] := by
  norm_num [ScaledLengthBound, squaredNorm, diagonalEight, Matrix.det_fin_two, Fin.sum_univ_two]

example {n : Nat} (basis : Basis n) (vector : Vector n) :
    ScaledLengthBound 1 1 basis vector ↔ LengthBound basis vector := by
  simp [ScaledLengthBound, LengthBound]

/-! Nonzeroness and lattice membership remain separate requirements; the
integer length inequality alone accepts zero and some non-lattice vectors. -/

example : LengthBound (1 : Basis 2) 0 ∧ ¬ ShortVector (1 : Basis 2) 0 := by
  simp [LengthBound, squaredNorm, ShortVector]

example : ¬ InLattice (2 • (1 : Basis 1)) ![1] := by
  rintro ⟨coefficients, h⟩
  have h0 := h 0
  norm_num [Fin.sum_univ_one] at h0
  omega

/-! Inputs for the existing reference program. -/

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

/-! Per-dimension contract and machine layout. -/

private theorem identity_input (n : Nat) : RiscvDimensionInput (1 : Basis n) := by
  refine ⟨by simp, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    norm_num [riscvDimensionEntryBits]
  · simp [hij, riscvDimensionEntryBits]

example : SupportedDimension 2 ∧ SupportedDimension 1024 := by
  unfold SupportedDimension
  decide

example (image : Riscv.Image) (cycles : Nat) :
    ¬ RiscvDimensionCertificate 1 image cycles 1 1 ∧ ¬ RiscvDimensionCertificate 1025 image cycles 1 1 := by
  constructor <;> intro h <;> have := h.1 <;> unfold SupportedDimension at this <;> omega

example : ¬ RiscvDimensionInput (0 : Basis 2) := by
  intro h
  simpa using h.1

private def widthLimits : Basis 2 := !![-4294967295, 0; 0, 4294967295]

private theorem widthLimits_admitted : RiscvDimensionInput widthLimits := by
  refine ⟨by norm_num [widthLimits, Matrix.det_fin_two], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [widthLimits, riscvDimensionEntryBits]

example : ¬ RiscvDimensionInput (!![4294967296, 0; 0, 1] : Basis 2) ∧
    ¬ RiscvDimensionInput (!![-4294967296, 0; 0, 1] : Basis 2) := by
  constructor <;> intro h <;> have boundary := h.2 0 0 <;>
    norm_num [riscvDimensionEntryBits] at boundary

example :
    let state := riscvDimensionInitial rvHaltImage widthLimits
    (state.getMem 0x10008).toInt = -4294967295 ∧ (state.getMem 0x10020).toInt = 4294967295 := by
  decide

example : riscvDimensionOutputBase 8 = 0x20000 ∧ riscvDimensionOutputBase 9 = 0x1000000 ∧
    riscvDimensionBuffers 1024 = [(0x10000, 8388616), (0x1000000, 8192)] := by decide

example (basis : Basis 1024) :
    let initial := riscvDimensionInitial rvHaltImage basis
    initial.getReg .x10 = 0x10000 ∧ initial.getReg .x11 = 0x1000000 ∧ initial.getReg .x12 = 1024 := by
  exact ⟨rfl, rfl, rfl⟩

/-! Reverse signs at two different offsets of the largest matrix. Reading the header,
first entry of row 1, last entry, and first word past the matrix checks the RV64 ABI. -/
private def largeBasis : Basis 1024 := fun i j =>
  if i = 1 ∧ j = 0 then -4294967295 else if i = 1023 ∧ j = 1023 then 4294967295 else 0

example :
    let state := riscvDimensionInitial rvHaltImage largeBasis
    state.getMem 0x10000 = 1024 ∧ (state.getMem 0x12008).toInt = -4294967295 ∧
      (state.getMem 0x810000).toInt = 4294967295 ∧ state.getMem 0x810008 = 0 := by decide

/-! Stores through the advertised pointer are decoded at both ends of a 1024-vector. -/
example :
    let outputBase := riscvDimensionOutputBase 1024
    let state := (Riscv.initialMachine.setMem 0x1000000 5).setMem 0x1001ff8 (BitVec.ofInt 64 (-7))
    let output : Vector 1024 := riscvOutputAt outputBase state
    output 0 = 5 ∧ output 1023 = -7 := by decide

example (n : Nat) (hn : SupportedDimension n) :
    rvHaltImage.Valid (riscvDimensionBuffers n) :=
  riscvDimensionBuffers_valid hn.2 (by decide)

private theorem haltImage_fails_dimension_two (a b : Nat) : ¬ RiscvDimensionCertificate 2 rvHaltImage 3 a b := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, solves⟩ := h
  have hnonzero := (solves 1 (identity_input 2)).2.1.1
  apply hnonzero
  funext i
  fin_cases i <;> decide

/-! Both endpoints must be covered, and an empty dimension range is ineligible. -/

example {image : Riscv.Image} {cycles a b : Nat} (h : RiscvPrefixCertificate 1024 image cycles a b) :
    RiscvDimensionCertificate 2 image cycles a b ∧ RiscvDimensionCertificate 1024 image cycles a b :=
  ⟨h.2 2 (by decide) (by decide), h.2 1024 (by decide) (by decide)⟩

/-! The scored theorem constrains the decoded output at the submitted multiplier
even on inputs at the new magnitude limit. -/
example {image : Riscv.Image} {maxDimension cycles a b : Nat}
    (h : RiscvPrefixCertificate maxDimension image cycles a b) :
    let result := Riscv.execute image cycles (riscvDimensionInitial image widthLimits)
    ScaledShortVector a b widthLimits (riscvOutputAt (riscvDimensionOutputBase 2) result.state) := by
  obtain ⟨_, _, _, _, _, _, _, solves⟩ := h.2 2 (by decide) h.1.1
  exact (solves widthLimits widthLimits_admitted).2.1

example (image : Riscv.Image) (cycles a b : Nat) :
    ¬ RiscvPrefixCertificate 1 image cycles a b ∧ ¬ RiscvPrefixCertificate 1025 image cycles a b := by
  constructor <;> intro h <;> have := h.1 <;> unfold SupportedDimension at this <;> omega

example {maxDimension cycles a b : Nat} {image : Riscv.Image}
    (h : RiscvPrefixCertificate maxDimension image cycles a b) : 0 < a ∧ 0 < b := by
  obtain ⟨_, _, _, _, _, ha, hb, _⟩ := h.2 2 (by decide) h.1.1
  exact ⟨ha, hb⟩

example (maxDimension a b : Nat) : ¬ RiscvPrefixCertificate maxDimension rvHaltImage 3 a b := by
  intro h
  exact haltImage_fails_dimension_two a b (h.2 2 (by decide) h.1.1)

end HermiteSVP.Tests
