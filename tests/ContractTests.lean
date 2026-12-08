import InputLayout
import LengthBounds
import RandomizedExecution
import Mathlib.Order.Interval.Finset.Fin

/-! Kernel-checked regressions for the lattice contract and the RISC-V interface. -/

namespace HermiteSVP.Tests

open ENNReal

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
    ScaledLengthBound 1 1 basis vector ↔ LengthBound basis vector :=
  scaledLengthBound_one_iff basis vector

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
  classical
  intro h
  obtain ⟨_, _, _, _, _, _, _, solves⟩ := h
  let state := riscvDimensionInitial rvHaltImage (1 : Basis 2)
  have emptyOutput : riscvOutputAt (riscvDimensionOutputBase 2)
      (Riscv.execute rvHaltImage 3 state).state = (0 : Vector 2) := by
    funext i
    fin_cases i <;> decide
  have chance := (solves 1 (identity_input 2)).2
  rw [Riscv.executeRandomized_eq_pure_of_success rvHaltImage 3 state (by decide), probEvent_pure] at chance
  simp [emptyOutput, ScaledShortVector] at chance

/-! Exactly 99 of 100 uniformly sampled outcomes clear the inclusive threshold. -/
example : Pr[fun i : Fin 100 => i.val < 99 | $ᵗ Fin 100] = (99 : ℝ≥0∞) / 100 := by
  rw [probEvent_uniformSample, Fintype.card_fin]
  congr 2

section

open Riscv

/-! If the first RAND64 word is zero, execute a four-cycle MUL. All other
words skip it. Both paths halt with exit code zero. -/
private def rareSlowPath : Riscv.Image :=
  { code := [0x00200293, 0x00000073, 0x00051463, 0x02838333,
             0x00100293, 0x00000513, 0x00000073], data := [] }

private abbrev slowInput := riscvDimensionInitial rareSlowPath (1 : Basis 2)

private def afterWord (word : BitVec 64) : State :=
  (((slowInput.setReg .x5 2).setPC 0x1004).setReg .x10 word).setPC 0x1008

/- The RAND64 word is uniform, so both branches are reachable. After the
first two instructions, the deterministic executor suffices for each branch. -/
set_option maxRecDepth 4096 in
private theorem branch_reachable (word : BitVec 64)
    (halted : (execute rareSlowPath 5 (afterWord word)).exit = .success) :
    ((execute rareSlowPath 5 (afterWord word)).charge 1).charge 1 ∈
      support (executeRandomized rareSlowPath 7 slowInput) := by
  let ready := (slowInput.setReg .x5 2).setPC 0x1004
  have first : executeRandomized rareSlowPath 7 slowInput =
      (fun (r : Execution) => r.charge 1) <$> executeRandomized rareSlowPath 6 ready := by
    rw [executeRandomized]
    rfl
  have draw : executeRandomized rareSlowPath 6 ready = (do
      let w ← $ᵗ BitVec 64
      return (← executeRandomized rareSlowPath 5 (afterWord w)).charge 1) := by
    have insn : fetch rareSlowPath ready = some (.base .ECALL) := by
      unfold fetch
      rw [show ready.pc = 0x1004 from rfl]
      rfl
    rw [executeRandomized, insn, if_pos (show ready.getReg .x5 = 2 from rfl)]
    rfl
  rw [first, support_map]
  refine ⟨_, ?_, rfl⟩
  rw [draw, mem_support_bind_iff]
  refine ⟨word, mem_support_uniformSample _, ?_⟩
  rw [executeRandomized_eq_pure_of_success _ _ _ halted, pure_bind, support_pure]
  rfl

example : (execute rareSlowPath 5 (afterWord 1)).cycles + 2 = 6 ∧
    (execute rareSlowPath 5 (afterWord 0)).cycles + 2 = 10 := by decide

example : ¬ RiscvDimensionSolvesWithin 2 rareSlowPath 7 1 1 := by
  intro h
  have within := ((h (1 : Basis 2) (identity_input 2)).1 _ (branch_reachable 0 (by decide))).2
  exact (by decide : ¬ (((execute rareSlowPath 5 (afterWord 0)).charge 1).charge 1).cycles ≤ 7) within

end

/-! Both endpoints must be covered, and an empty dimension range is ineligible. -/

example {image : Riscv.Image} {cycles a b : Nat} (h : RiscvPrefixCertificate 1024 image cycles a b) :
    RiscvDimensionCertificate 2 image cycles a b ∧ RiscvDimensionCertificate 1024 image cycles a b :=
  ⟨h.2 2 (by decide) (by decide), h.2 1024 (by decide) (by decide)⟩

/-! The scored theorem constrains the decoded output at the submitted multiplier
even on inputs at the new magnitude limit. -/
example {image : Riscv.Image} {maxDimension cycles a b : Nat}
    (h : RiscvPrefixCertificate maxDimension image cycles a b) :
    let run := Riscv.executeRandomized image cycles (riscvDimensionInitial image widthLimits)
    (99 : ℝ≥0∞) / 100 ≤ Pr[fun r => r.exit = .success ∧
      ScaledShortVector a b widthLimits (riscvOutputAt (riscvDimensionOutputBase 2) r.state) | run] := by
  obtain ⟨_, _, _, _, _, _, _, solves⟩ := h.2 2 (by decide) h.1.1
  exact (solves widthLimits widthLimits_admitted).2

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

namespace Rand64Probability

open Riscv RiscvZkvm.Rv64

private theorem card_ge (limit : BitVec 64) :
    (Finset.univ.filter fun w : BitVec 64 => limit.toNat ≤ w.toNat).card = 2 ^ 64 - limit.toNat := by
  calc
    _ = (Finset.Ici limit.toFin).card := by
      apply Finset.card_bij (fun w _ => w.toFin)
      · exact fun _ hw => Finset.mem_Ici.mpr (Finset.mem_filter.mp hw).2
      · exact fun _ _ _ _ h => BitVec.toFin_inj.mp h
      · intro i hi
        exact ⟨BitVec.ofFin i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ici.mp hi : limit.toFin ≤ i)⟩, rfl⟩
    _ = _ := Fin.card_Ici _

/-- The caller holds the limit in x6. `SLTU a0,a0,t1` turns a draw below
the limit into a nonzero exit code. -/
private def image : Image :=
  { code := [0x00000073, 0x00653533, 0x00100293, 0x00000073], data := [] }

private def run (limit : BitVec 64) :=
  executeRandomized image 4 ((initialMachine.setReg .x5 2).setReg .x6 limit)

/-! The three instructions after a draw compare it with the limit, select HALT,
and use that comparison as the exit code. -/
private def afterDraw (limit word : BitVec 64) : State :=
  let start := ((initialMachine.setReg .x5 2).setReg .x6 limit).setReg .x10 word
  let compared := execInstrBr (start.setPC 0x1004) (.SLTU .x10 .x10 .x6)
  execInstrBr compared (.ADDI .x5 .x0 1)

private def result (limit word : BitVec 64) : Execution :=
  (haltResult (afterDraw limit word)).charge 3

set_option maxRecDepth 4096 in
private theorem run_eq (limit : BitVec 64) : run limit = result limit <$> ($ᵗ BitVec 64) := by
  let start := (initialMachine.setReg .x5 2).setReg .x6 limit
  have fetch_pc (state : State) (pc : Word) (h : state.pc = pc) :
      fetch image state = fetch image (initialMachine.setPC pc) := by subst pc; rfl
  have f0 : fetch image start = some (.base .ECALL) := by rw [fetch_pc _ 0x1000 rfl]; rfl
  change executeRandomized image 4 start = _
  rw [executeRandomized, f0, if_pos (show start.getReg .x5 = 2 from rfl)]
  change (do let w ← $ᵗ BitVec 64
             return (← executeRandomized image 3 ((start.setReg .x10 w).setPC 0x1004)).charge 1) = _
  rw [map_eq_bind_pure_comp]
  congr 1
  funext word
  let s1 := (start.setReg .x10 word).setPC 0x1004
  let s2 := execInstrBr s1 (.SLTU .x10 .x10 .x6)
  let s3 := afterDraw limit word
  have f1 : fetch image s1 = some (.base (.SLTU .x10 .x10 .x6)) := by
    rw [fetch_pc _ 0x1004 rfl]; rfl
  have f2 : fetch image s2 = some (.base (.ADDI .x5 .x0 1)) := by
    rw [fetch_pc _ 0x1008 rfl]; rfl
  have f3 : fetch image s3 = some (.base .ECALL) := by
    rw [fetch_pc _ 0x100c rfl]; rfl
  have step1 : executeRandomized image 3 s1 =
      (fun r : Execution => r.charge 1) <$> executeRandomized image 2 s2 := by
    rw [executeRandomized, f1]
    rfl
  have step2 : executeRandomized image 2 s2 =
      (fun r : Execution => r.charge 1) <$> executeRandomized image 1 s3 := by
    rw [executeRandomized, f2]
    rfl
  have step3 : executeRandomized image 1 s3 = pure (haltResult s3) := by
    have halt : s3.getReg .x5 ≠ 2 := by change (1 : Word) ≠ 2; decide
    rw [executeRandomized, f3, if_neg halt]
  change (executeRandomized image 3 s1 >>= _) = _
  rw [step1, step2, step3, map_pure, map_pure, pure_bind]
  rfl

private theorem success_iff (limit word : BitVec 64) :
    (result limit word).exit = .success ↔ limit.toNat ≤ word.toNat := by
  change (if true && decide ((if word.ult limit then (1 : BitVec 64) else 0) = 0)
    then Exit.success else .failure) = .success ↔ _
  by_cases h : word.toNat < limit.toNat <;> simp [BitVec.ult_eq_decide, h]
  exact Nat.le_of_not_gt h

private theorem chance (limit : BitVec 64) :
    Pr[fun r => r.exit = .success | run limit] = ((2 ^ 64 - limit.toNat : Nat) : ℝ≥0∞) / 2 ^ 64 := by
  rw [run_eq, probEvent_map]
  have criterion : (fun r : Execution => r.exit = .success) ∘ result limit =
      (fun w : BitVec 64 => limit.toNat ≤ w.toNat) := by funext w; exact propext (success_iff limit w)
  rw [criterion, probEvent_uniformSample, card_ge, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  norm_num

/-- The same instructions pass at 127/128 and fail at 63/64. -/
example : (99 : ℝ≥0∞) / 100 ≤ Pr[fun r => r.exit = .success | run (2 ^ 57)] ∧
    ¬ (99 : ℝ≥0∞) / 100 ≤ Pr[fun r => r.exit = .success | run (2 ^ 58)] := by
  rw [chance, chance]
  change (99 : ℝ≥0∞) / 100 ≤ ((2^64 - 2^57 : Nat) : ℝ≥0∞) / 2^64 ∧
      ¬ (99 : ℝ≥0∞) / 100 ≤ ((2^64 - 2^58 : Nat) : ℝ≥0∞) / 2^64
  norm_num
  constructor
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  · apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num

end Rand64Probability

end HermiteSVP.Tests
