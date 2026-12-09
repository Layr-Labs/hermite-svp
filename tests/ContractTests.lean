import RandomizedExecution
import OutputCapacity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Interval.Finset.Fin

/-! Kernel-checked regressions for the lattice contract and the RISC-V interface. -/

namespace HermiteSVP.Tests

open ENNReal

private def skew : Basis 2 := !![7, 8; 6, 7]

/-! This determinant-one basis has long supplied columns. Subtracting its first
column from its second gives a short vector in the lattice. -/

example : skew.det = 1 := by
  norm_num [skew, Matrix.det_fin_two]

example : EntriesFit 4 skew := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [skew]

example : ¬ EntriesFit 3 skew := by
  intro h
  have boundary := h 0 1
  norm_num [skew] at boundary

private theorem skew_admitted : RiscvDimensionInput skew := by
  refine ⟨by norm_num [skew, Matrix.det_fin_two], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [skew, show riscvDimensionEntryBits 2 = 17 by decide]

/-- At multiplier four the difference of the two columns fits while the first column is too long. -/
example : GaussianShortVector 4 1 skew ![1, 1] ∧ ¬ GaussianLengthBound 4 1 skew ![7, 6] := by
  have radius : gaussianRadius 2 = 1 / Real.sqrt Real.pi := by norm_num [gaussianRadius]
  have upper : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have lower : 1 < Real.sqrt Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
  have positive := Real.sqrt_pos.mpr Real.pi_pos
  have small : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have large : 4 < Real.sqrt 85 := Real.lt_sqrt_of_sq_lt (by norm_num)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have mismatch := congrFun h 0
      norm_num at mismatch
    · refine ⟨![-1, 1], ?_⟩
      intro i
      fin_cases i <;> norm_num [skew, Fin.sum_univ_two]
    · norm_num [GaussianLengthBound, radius, squaredNorm, skew, Matrix.det_fin_two, Fin.sum_univ_two]
      calc Real.sqrt 2 ≤ 2 := small
           _ ≤ _ := by field_simp [positive]; linarith
  · norm_num [GaussianLengthBound, radius, squaredNorm, skew, Matrix.det_fin_two, Fin.sum_univ_two]
    calc _ ≤ (4 : ℝ) := by field_simp [positive]; linarith
         _ < _ := large

/-- A short nonzero ambient vector still has to belong to the input lattice. -/
example : ¬ InLattice (2 • (1 : Basis 2)) ![1, 0] := by
  rintro ⟨coefficients, h⟩
  have h0 := h 0
  norm_num [Fin.sum_univ_two] at h0
  omega

private def rvHaltImage : Riscv.Image :=
  { code := [0x00100293, 0x00000513, 0x00000073], data := [] }

/-- With eight bytes of scratch, check the startup registers, the row-major input header and
payload, and zeroed output and scratch on the physical memory image. -/
example :
    let state := riscvDimensionInitial rvHaltImage skew (fixedSpaceBits 2 rvHaltImage 1 1 + 64) 1 1
    state.pc = 0x1000 ∧ state.getReg .x2 = 0 ∧
    state.getReg .x10 = 0x200000 ∧ state.getReg .x11 = 0x200028 ∧ state.getReg .x12 = 2 ∧
    state.getReg .x13 = 1 ∧ state.getReg .x14 = 1 ∧ state.getReg .x15 = 0x200038 ∧ state.getReg .x16 = 8 ∧
    state.getMem 0x200000 = 2 ∧ state.getMem 0x200008 = 7 ∧ state.getMem 0x200010 = 8 ∧
    state.getMem 0x200018 = 6 ∧ state.getMem 0x200020 = 7 ∧ state.getMem 0x200028 = 0 ∧
    state.getMem 0x200030 = 0 ∧ state.getMem 0x200038 = 0 := by decide

/-- HALT alone meets the resource bounds and exits successfully. Its zero output gives
success probability zero on this eligible basis, so it cannot earn a certificate. -/
example : ¬ RiscvDimensionCertificate 2 rvHaltImage 3 (fixedSpaceBits 2 rvHaltImage 1 1) 1 1 := by
  intro certificate
  let S := fixedSpaceBits 2 rvHaltImage 1 1
  let initial := riscvDimensionInitial rvHaltImage skew S 1 1
  let regions := some (dimensionRegions 2 rvHaltImage S 1 1)
  let result := Riscv.execute rvHaltImage 3 initial regions
  have success : result.exit = .success := by decide
  have zero : riscvDimensionOutput 2 1 1 result.state = 0 := by funext i; fin_cases i <;> decide
  have qualifies := (certificate.2.2.2.2.2.2.2 skew skew_admitted).2
  change REQUIRED_SUCCESS_PROBABILITY ≤ Pr[fun r => r.exit = .success ∧
    GaussianShortVector 1 1 skew (riscvDimensionOutput 2 1 1 r.state) |
    Riscv.executeRandomized rvHaltImage 3 initial regions] at qualifies
  classical
  rw [Riscv.executeRandomized_eq_pure_of_success _ _ _ success, probEvent_pure] at qualifies
  change REQUIRED_SUCCESS_PROBABILITY ≤ (if result.exit = .success ∧
    GaussianShortVector 1 1 skew (riscvDimensionOutput 2 1 1 result.state) then 1 else 0) at qualifies
  simp [zero, GaussianShortVector, REQUIRED_SUCCESS_PROBABILITY] at qualifies

/-! Per-dimension contract and machine layout. -/

example : SupportedDimension 2 ∧ SupportedDimension 1024 := by unfold SupportedDimension; decide

example (image : Riscv.Image) (W S : Nat) :
    ¬ RiscvDimensionCertificate 1 image W S 1 1 ∧ ¬ RiscvDimensionCertificate 1025 image W S 1 1 := by
  constructor <;> intro h <;> have := h.1 <;> unfold SupportedDimension at this <;> omega

example : ¬ RiscvDimensionInput (0 : Basis 2) := by
  intro h
  simpa using h.1

/-- For the determinant-one square lattice, the exact Gaussian radius is 1/sqrt(pi).
The unit vector misses the gamma-one bound and meets the gamma-two bound. -/
example : ¬ GaussianLengthBound 1 1 (1 : Basis 2) ![1, 0] ∧
    GaussianLengthBound 2 1 (1 : Basis 2) ![1, 0] := by
  have radius : gaussianRadius 2 = 1 / Real.sqrt Real.pi := by
    norm_num [gaussianRadius]
  have lower : 1 < Real.sqrt Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
  have upper : Real.sqrt Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hpos := Real.sqrt_pos.mpr Real.pi_pos
  simp only [GaussianLengthBound, radius, Matrix.det_one, Nat.cast_ofNat, Nat.cast_one]
  norm_num [squaredNorm, Fin.sum_univ_two]
  constructor <;> field_simp [hpos] <;> linarith

private def widthLimits : Basis 2 := !![-131071, 0; 0, 131071]

private theorem widthLimits_admitted : RiscvDimensionInput widthLimits := by
  refine ⟨by norm_num [widthLimits, Matrix.det_fin_two], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [widthLimits, show riscvDimensionEntryBits 2 = 17 by decide]

example : ¬ RiscvDimensionInput (!![131072, 0; 0, 1] : Basis 2) ∧
    ¬ RiscvDimensionInput (!![-131072, 0; 0, 1] : Basis 2) := by
  constructor <;> intro h <;> have boundary := h.2 0 0 <;>
    norm_num [show riscvDimensionEntryBits 2 = 17 by decide] at boundary

example : riscvDimensionEntryBits 400 = 116 ∧ inputLimbs 400 = 2 ∧
    riscvDimensionEntryBits 1024 = 272 ∧ inputLimbs 1024 = 5 := by decide

private theorem decodeSigned_congr {limbs : Nat} {f g : Nat → BitVec 64} (h : ∀ k < limbs, f k = g k) :
    decodeSigned limbs f = decodeSigned limbs g := by
  match limbs with
  | 0 => rfl
  | 1 => simp only [decodeSigned, h 0 (by decide)]
  | k + 2 =>
    simp only [decodeSigned, h 0 (by omega)]
    congr 2
    exact decodeSigned_congr (limbs := k + 1) fun i hi => h (i+1) (by omega)

/-- The ABI faithfully represents every entry of every eligible input, with either sign. -/
example {n : Nat} (hn : n ≤ 1024) (image : Riscv.Image) (basis : Basis n)
    (hB : RiscvDimensionInput basis) (S a b : Nat) (i j : Fin n) :
    let start := (n * i.val + j.val) * inputLimbs n + 1
    let initial := riscvDimensionInitial image basis S a b
    decodeSigned (inputLimbs n) (fun k => initial.getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (start + k)))) = basis i j := by
  intro start initial
  have room : riscvDimensionEntryBits n + SIGN_BIT_COUNT ≤ WORD_BITS * inputLimbs n :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  simp only [SIGN_BIT_COUNT, WORD_BITS] at room
  have hlimbs : 0 < inputLimbs n := by omega
  have hbits : riscvDimensionEntryBits n ≤ 64 * inputLimbs n - 1 := by omega
  have habs := lt_of_lt_of_le (hB.2 i j) (Nat.pow_le_pow_right (by decide : 0 < 2) hbits)
  have hi : |basis i j| < (2 : Int) ^ (64 * inputLimbs n - 1) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast habs
  have hass := abs_lt.mp hi
  have point (k : Nat) (hk : k < inputLimbs n) :
      initial.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (start + k))) = signedLimb (basis i j) k := by
    simpa only [initial, start, Nat.add_right_comm _ 1 k] using dimensionInitial_limb hn image basis S a b i j k hk
  rw [← decodeSigned_signedLimb hlimbs (basis i j) hass.1.le hass.2]
  apply decodeSigned_congr
  exact point

/-- Full-rank triangular matrix; both signs cross the 64-bit boundary. -/
private def wideBasis : Basis 400 := fun i j =>
  if i = j then 1 else if i = 0 ∧ j = 1 then (2^115 + 17 : Int)
  else if i = 0 ∧ j = 2 then -(2^115 + 19 : Int) else 0

/-- Read the actual two-limb input cells (one header word and two words per entry). -/
example :
    let state := riscvDimensionInitial rvHaltImage wideBasis 0 1 1
    let cell := fun (entry : Nat) => decodeSigned 2 fun k => state.getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + 2 * entry + k)))
    cell 1 = (2^115 + 17 : Int) ∧ cell 2 = -(2^115 + 19 : Int) := by decide

/-- Each output coordinate has three limbs here; the top limb provides the sign,
and bit 63 of the low limb may be set independently. -/
example :
    let value : Int := -(2^130 + 2^63 + 7)
    let out := riscvDimensionOutputBase 400
    let state := ((Riscv.initialMachine.setMem (BitVec.ofNat 64 out) (signedLimb value 0)).setMem
      (BitVec.ofNat 64 (out+8)) (signedLimb value 1)).setMem (BitVec.ofNat 64 (out+16)) (signedLimb value 2)
    outputLimbs 400 1 1 = 3 ∧ riscvDimensionOutput 400 1 1 state 0 = value := by decide

example : outputLimbs 2 (2^100) 1 > inputLimbs 2 ∧ outputLimbs 2 1 1 = outputLimbs 2 11 11 := by decide

/-- Count 3 instruction words, 5 data bytes, both full buffers, and 33 architectural words. -/
private def withData : Riscv.Image := {rvHaltImage with data := [1, 2, 3, 4, 5]}
example : fixedSpaceBits 2 withData 1 1 = 2696 ∧
    ¬ DimensionLayoutValid 2 withData 2695 1 1 ∧ DimensionLayoutValid 2 withData 2696 1 1 ∧
    (dimensionRegions 2 withData (2696+15) 1 1).scratch.2 = 1 := by unfold DimensionLayoutValid; decide

/-- Scratch for an image with no embedded data may end exactly at 2^64. -/
example :
    let scratchBase := (dimensionRegions 2 rvHaltImage 0 1 1).scratch.1
    let S := fixedSpaceBits 2 rvHaltImage 1 1 + 8 * (2 ^ 64 - scratchBase)
    Riscv.dataBase rvHaltImage = 2 ^ 64 ∧ DimensionLayoutValid 2 rvHaltImage S 1 1 ∧
      ¬ DimensionLayoutValid 2 rvHaltImage (S + 8) 1 1 := by unfold DimensionLayoutValid; decide

/-- A five-byte image payload is readable at its aligned high address. Its
alignment padding is inaccessible and stores to the payload are denied. -/
example :
    let base := 2 ^ 64 - 16
    let S := fixedSpaceBits 2 withData 1 1
    let state := riscvDimensionInitial withData skew S 1 1
    let regions := dimensionRegions 2 withData S 1 1
    state.getReg .x2 = BitVec.ofNat 64 base ∧ state.getMem (BitVec.ofNat 64 base) = 0x0504030201 ∧
      regions.permits withData (base + 4) 1 false = true ∧
      regions.permits withData (base + 4) 1 true = false ∧
      regions.permits withData (base + 5) 1 false = false := by decide

example : ¬ RiscvDimensionCertificate 2 withData 3 2695 1 1 := by
  intro cert
  exact (by unfold DimensionLayoutValid; decide : ¬ DimensionLayoutValid 2 withData 2695 1 1) cert.2.2.1

/-- For any admitted layout the fixed allocation plus all addressable scratch
fits within the bit budget, including a claim not divisible by eight. -/
example {n S a b : Nat} {image : Riscv.Image} (layout : DimensionLayoutValid n image S a b) :
    fixedSpaceBits n image a b + 8 * (dimensionRegions n image S a b).scratch.2 ≤ S := by
  have := layout.2.1
  simp only [dimensionRegions]
  omega

example {n W S a b : Nat} {image : Riscv.Image} (h : RiscvDimensionCertificate n image W S a b)
    (basis : Basis n) (input : RiscvDimensionInput basis) :
    let run := Riscv.executeRandomized image W (riscvDimensionInitial image basis S a b)
      (some (dimensionRegions n image S a b))
    ∀ result ∈ support run, result.exit ≠ .spaceViolation ∧ result.exit ≠ .unfinished ∧ result.cycles ≤ W := by
  intro run result reachable
  obtain ⟨exit, cycles⟩ := (h.2.2.2.2.2.2.2 basis input).1 result reachable
  rcases exit with ok | fault
  · simp [ok, cycles]
  · simp [fault, cycles]

/-- The scored threshold is inclusive even for the widest legal negative entry. -/
example {image : Riscv.Image} {W S a b : Nat} (h : RiscvDimensionCertificate 2 image W S a b) :
    let run := Riscv.executeRandomized image W (riscvDimensionInitial image widthLimits S a b)
      (some (dimensionRegions 2 image S a b))
    REQUIRED_SUCCESS_PROBABILITY ≤ Pr[fun r => r.exit = .success ∧
      GaussianShortVector a b widthLimits (riscvDimensionOutput 2 a b r.state) | run] :=
  (h.2.2.2.2.2.2.2 widthLimits widthLimits_admitted).2

example : Pr[fun i : Fin 100 => i.val < 99 | $ᵗ Fin 100] = REQUIRED_SUCCESS_PROBABILITY := by
  rw [REQUIRED_SUCCESS_PROBABILITY, probEvent_uniformSample, Fintype.card_fin]
  congr 2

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
example : REQUIRED_SUCCESS_PROBABILITY ≤ Pr[fun r => r.exit = .success | run (2 ^ 57)] ∧
    ¬ REQUIRED_SUCCESS_PROBABILITY ≤ Pr[fun r => r.exit = .success | run (2 ^ 58)] := by
  rw [chance, chance]
  change REQUIRED_SUCCESS_PROBABILITY ≤ ((2^64 - 2^57 : Nat) : ℝ≥0∞) / 2^64 ∧
      ¬ REQUIRED_SUCCESS_PROBABILITY ≤ ((2^64 - 2^58 : Nat) : ℝ≥0∞) / 2^64
  norm_num [REQUIRED_SUCCESS_PROBABILITY]
  constructor
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  · apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num

end Rand64Probability

end HermiteSVP.Tests
