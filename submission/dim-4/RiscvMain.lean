import DeterministicCertificate
import RiscvArtifact
import Submission.Dim4EnumDriver
import Submission.Dim4LLLMain

namespace HermiteSVP.RiscvChallenge

open Dim4 Riscv RiscvCandidate RiscvZkvm.Rv64

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 4

def cycleBound : Nat := 883000000

def spaceBound : Nat := 35840

def gammaNumerator : Nat := 1189208

def gammaDenominator : Nat := 1000000

private theorem inputLimbs_eq_one {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp1 : 1 ≤ p) (hp4 : p ≤ 4) :
    outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by
  unfold outputLimbs GAMMA_NUM GAMMA_DEN; interval_cases p <;> decide

private theorem sbOk_of_layout {p k : Nat} (hk : 1 ≤ k ∧ k ≤ 4) (hkp : k ≤ p) (hp : p ≤ 4) :
    SbOk p k (scratchBase p k) := by
  have iw := inputLimbs_eq_one (by omega) hp
  have ow := outputLimbs_eq_one (by omega) hp
  have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk.2 hk.2
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold scratchBase riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE; rw [iw, ow]; omega
  · unfold outAddr outBase scratchBase outputBytes; rw [ow]; omega
  · unfold scratchBase riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE SCRATCH_BYTES
    rw [iw, ow]; omega

private theorem mem_setReg (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).mem = s.mem := by
  cases r <;> rfl

private theorem hmem_init (img : Riscv.Image) {p k S a b : Nat} (basis : Basis k) :
    (riscvDimensionInitial p img basis S a b).mem =
      fun word : BitVec 64 =>
        if DIMENSION_INPUT_BASE ≤ word.toNat ∧ word.toNat < riscvDimensionOutputBase p k then
          dimensionInputWord p basis ((word.toNat - DIMENSION_INPUT_BASE) / 8)
        else if Riscv.dataBase img ≤ word.toNat then
          img.dataWord (word.toNat - Riscv.dataBase img)
        else 0 := by
  unfold riscvDimensionInitial; dsimp only
  rw [mem_setReg, mem_setReg, mem_setReg, mem_setReg, mem_setReg, mem_setReg, mem_setReg, mem_setReg]

private theorem bmod_2_64_of_bounds {x : Int} (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    x.bmod (2 ^ 64) = x := by
  unfold Int.bmod; dsimp only
  change (if x % 18446744073709551616 < 9223372036854775808
          then x % 18446744073709551616
          else x % 18446744073709551616 - 18446744073709551616) = x
  by_cases h0 : 0 ≤ x
  · rw [Int.emod_eq_of_lt h0 (by linarith), ite_eq_left (by linarith)]
  · have hm : x % 18446744073709551616 = x + 18446744073709551616 := by
      have h1 : (x + 18446744073709551616) % 18446744073709551616 = x + 18446744073709551616 :=
        Int.emod_eq_of_lt (by linarith) (by linarith)
      rwa [Int.add_emod_right] at h1
    rw [hm, ite_eq_right (by linarith)]; ring

private theorem hasB_initial {img : Riscv.Image} {p k S a b : Nat} (basis : Basis k) (hk : 1 ≤ k ∧ k ≤ 4) (_hkp : k ≤ p)
    (hp : p ≤ 4) (hfit : EntriesFit (riscvDimensionEntryBits p) basis) :
    HasB (riscvDimensionInitial p img basis S a b) k
      (fun i j => basis i j) := by
  have hp1 : 1 ≤ p := by omega
  have iw := inputLimbs_eq_one hp1 hp
  have hbits : riscvDimensionEntryBits p = 17 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    interval_cases p <;> decide
  intro i j
  have hidx : k * i.val + j.val < k * k := by nlinarith [i.isLt, j.isLt]
  have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk.2 hk.2
  have hlo : DIMENSION_INPUT_BASE ≤ bAddr k i.val j.val := by unfold bAddr BBase; omega
  have hhi : bAddr k i.val j.val < riscvDimensionOutputBase p k := by
    unfold bAddr BBase riscvDimensionOutputBase inputBytes; rw [iw]; omega
  have haddr_lt : bAddr k i.val j.val < 2 ^ 64 := by
    unfold bAddr BBase DIMENSION_INPUT_BASE; omega
  have htoNat : (BitVec.ofNat 64 (bAddr k i.val j.val)).toNat = bAddr k i.val j.val :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr_lt)
  have hdiv : (bAddr k i.val j.val - DIMENSION_INPUT_BASE) / 8 = (k * i.val + j.val) + 1 := by
    unfold bAddr BBase; omega
  have hq : (k * i.val + j.val) / k = i.val := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hr : (k * i.val + j.val) % k = j.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hword : rdW (riscvDimensionInitial p img basis S a b)
      (bAddr k i.val j.val) = BitVec.ofInt 64 (basis i j) := by
    change (riscvDimensionInitial p img basis S a b).mem (BitVec.ofNat 64 (bAddr k i.val j.val)) = _
    rw [hmem_init]; dsimp only
    rw [htoNat, ite_eq_left ⟨hlo, hhi⟩, hdiv]
    simp only [dimensionInputWord, iw, Nat.div_one, Nat.mod_one, hq, hr, i.isLt, j.isLt,
      and_self, dite_true, signedLimb]
  rw [hword, BitVec.toInt_ofInt]
  have hmag := hfit i j
  rw [hbits] at hmag
  have hlt : -(2 ^ 63 : Int) ≤ basis i j ∧ basis i j < 2 ^ 63 := by
    have : (basis i j).natAbs < 2 ^ 17 := hmag
    omega
  exact bmod_2_64_of_bounds hlt.1 hlt.2

private theorem inLattice_of_sameRowLat {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {bx : Fin k → Int} (hlat : SameRowLat (fun i j => basis j i) B) :
    InLattice basis (fun r => ∑ j : Fin k, bx j * B j r) := by
  have hrow : ∀ j : Fin k, ∃ c : Fin k → Int, ∀ r : Fin k, B j r = ∑ t : Fin k, basis r t * c t := by
    intro j
    obtain ⟨c, hc⟩ := hlat.1 j
    refine ⟨c, fun r => ?_⟩
    rw [hc r]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  choose C hC using hrow
  refine ⟨fun t => ∑ j : Fin k, bx j * C j t, fun r => ?_⟩
  calc ∑ j : Fin k, bx j * B j r
      = ∑ j : Fin k, bx j * ∑ t : Fin k, basis r t * C j t :=
        Finset.sum_congr rfl fun j _ => by rw [hC j r]
    _ = ∑ j : Fin k, ∑ t : Fin k, basis r t * (bx j * C j t) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin k, ∑ j : Fin k, basis r t * (bx j * C j t) := Finset.sum_comm
    _ = ∑ t : Fin k, basis r t * ∑ j : Fin k, bx j * C j t :=
        Finset.sum_congr rfl fun t _ => (Finset.mul_sum ..).symm

private theorem qform_gramMat_eq_sqNorm {k : Nat} (B : Fin k → Fin k → Int) (bx : Fin k → Int) :
    qform (gramMat B) bx = squaredNorm (fun r => ∑ j : Fin k, bx j * B j r) := by
  unfold qform squaredNorm gramMat vdot
  simp only [Matrix.of_apply]
  have hL : (∑ i : Fin k, ∑ j : Fin k, bx i * (∑ r : Fin k, B i r * B j r) * bx j) =
      ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, bx i * (B i r * B j r) * bx j
        = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, bx i * (B i r * B j r) * bx j :=
          Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, (bx i * B i r) * (bx j * B j r) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  rw [hL]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

private theorem run_k_ge2_branch {regions : MemoryRegions} {p k sb : Nat} {B : Fin k → Fin k → Int}
    (s : State) (hk : 2 ≤ k ∧ k ≤ 4)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 25))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (8 * k))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 BBase)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (outBase p k))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 k)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 sb)
    (hB : HasB s k B) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 2 2 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * 30) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (8 * k) ∧
      s'.getReg .x24 = BitVec.ofNat 64 BBase ∧
      s'.getReg .x25 = BitVec.ofNat 64 (outBase p k) ∧
      s'.getReg .x26 = BitVec.ofNat 64 k ∧
      s'.getReg .x27 = BitVec.ofNat 64 sb ∧
      HasB s' k B := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have ps1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 26) := by
    have hpc1 : s1.pc = s.pc + 4 := by rfl
    rw [hpc1, hpc]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _; rw [← BitVec.ofNat_add]
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 1 := by
    dsimp only [s1, execInstrBr]
    rw [gr_pc_eq (by decide : Reg.x5 ≠ .x0), show s.getReg .x0 = 0#64 by simp [MachineState.getReg], bv64_sext_1_l]
    apply BitVec.eq_of_toNat_eq; simp
  have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 k := by
    dsimp only [s1, execInstrBr]
    exact (gr_pc_ne (by decide : Reg.x5 ≠ .x26)).trans hs10
  have hne : (s1.getReg .x26 != s1.getReg .x5) = true := by
    rw [hs1_26, hs1_5]; apply bne_iff_ne.mpr
    intro he; have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
  let s2 := execInstrBr s1 (.BNE .x26 .x5 16)
  have ps2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 30) := by
    have hpc2 : s2.pc = s1.pc + signExtend13 (16 : BitVec 13) := by
      dsimp only [s2, execInstrBr]; rw [ite_eq_left hne]; rfl
    rw [hpc2, ps1, show signExtend13 (16 : BitVec 13) = BitVec.ofNat 64 16 by
      apply BitVec.eq_of_toNat_eq; unfold signExtend13
      have hm : (16 : BitVec 13).msb = false := by rw [BitVec.msb_eq_toNat]; norm_num
      rw [BitVec.toNat_signExtend, hm, BitVec.toNat_ofNat]; simp only [Bool.false_eq_true, ite_false]; norm_num,
      ← BitVec.ofNat_add]
  have r0 := b_pure (regions := regions) s 25 _ (by decide) hpc dec_25
  have r1 := b_pure (regions := regions) s1 26 _ (by decide) ps1 dec_26
  have hr_mem : s2.mem = s.mem := by
    have hm2 : s2.mem = s1.mem := by dsimp only [s2, execInstrBr]; rw [ite_eq_left hne]; rfl
    exact hm2
  have hgr_bne : ∀ r : Reg, s2.getReg r = s1.getReg r := fun r => by
    dsimp only [s2, execInstrBr]; rw [ite_eq_left hne]; rfl
  exact ⟨s2, (GuardedRunsLe.of_exact (r0.thenDo r1)).mono le_rfl (by simp only [instructionCycles]; omega),
    ps2,
    (hgr_bne .x23).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x23)).trans hs7),
    (hgr_bne .x24).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x24)).trans hs8),
    (hgr_bne .x25).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x25)).trans hs9),
    (hgr_bne .x26).trans hs1_26,
    (hgr_bne .x27).trans ((gr_pc_ne (by decide : Reg.x5 ≠ .x27)).trans hs11),
    hB.of_eq fun a _ _ => by simp [rdW, MachineState.getMem, hr_mem]⟩

private theorem hermite_bound_of_int {k : Nat} {basis : Basis k} {v : Vector k}
    (hk : 2 ≤ k ∧ k ≤ 4)
    (hint : if k = 4 then squaredNorm v ^ 4 ≤ 4 * basis.det ^ 2
            else if k = 3 then squaredNorm v ^ 3 ≤ 2 * basis.det ^ 2
            else 3 * squaredNorm v ^ 2 ≤ 4 * basis.det ^ 2) :
    HermiteLengthBound GAMMA_NUM GAMMA_DEN basis v := by
  have hsq_nn : 0 ≤ (squaredNorm v : ℝ) := by
    exact_mod_cast (Finset.sum_nonneg fun i _ => sq_nonneg (v i) : 0 ≤ squaredNorm v)
  have hrhs_nn : 0 ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by
    positivity
  unfold HermiteLengthBound
  have hpow : (Real.sqrt (squaredNorm v : ℝ)) ^ (2 * k) ≤
      ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by
    have hL : (Real.sqrt (squaredNorm v : ℝ)) ^ (2 * k) = (squaredNorm v : ℝ) ^ k := by
      rw [pow_mul, Real.sq_sqrt hsq_nn]
    have hR : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (2 * k) =
        ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ (2 * k) * (basis.det : ℝ) ^ 2 := by
      rw [mul_pow]
      congr 1
      have hdet_nn : 0 ≤ (|basis.det| : ℝ) := by positivity
      have hexp : ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (2 * k) = (|basis.det| : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_nn]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        rw [show (k : ℝ)⁻¹ * ((2 * k : Nat) : ℝ) = (2 : ℝ) by push_cast; field_simp [hk0]]
        norm_cast
      rw [hexp]
      simp [sq_abs]
    rw [hL, hR]
    have hd_nn : 0 ≤ (basis.det : ℝ) ^ 2 := sq_nonneg _
    obtain ⟨hk2, hk4⟩ := hk
    interval_cases k
    · simp only [show ¬(2 = 4) by decide, show ¬(2 = 3) by decide, ite_false] at hint
      have hQ : (squaredNorm v : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * (basis.det : ℝ) ^ 2 := by
        have : (3 : ℝ) * (squaredNorm v : ℝ) ^ 2 ≤ 4 * (basis.det : ℝ) ^ 2 := by exact_mod_cast hint
        linarith
      have hc : (4 / 3 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 4 := by
        unfold GAMMA_NUM GAMMA_DEN; norm_num
      nlinarith
    · simp only [show ¬(3 = 4) by decide, ite_true, ite_false] at hint
      have hQ : (squaredNorm v : ℝ) ^ 3 ≤ 2 * (basis.det : ℝ) ^ 2 := by exact_mod_cast hint
      have hc : (2 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 6 := by
        unfold GAMMA_NUM GAMMA_DEN; norm_num
      nlinarith
    · simp only [ite_true] at hint
      have hQ : (squaredNorm v : ℝ) ^ 4 ≤ 4 * (basis.det : ℝ) ^ 2 := by exact_mod_cast hint
      have hc : (4 : ℝ) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 8 := by
        unfold GAMMA_NUM GAMMA_DEN; norm_num
      nlinarith
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hrhs_nn (by omega : 2 * k ≠ 0)).mp hpow

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide,
    by rw [show image = Dim4.image from rfl]; simp [Dim4.image_code_len, Dim4.codeLen],
    by unfold cycleBound MAX_CYCLES; omega, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hk4 : k ≤ 4 := by omega
  have hp1 : 1 ≤ p := by omega
  have hp4 : p ≤ 4 := hpn
  have iw := inputLimbs_eq_one hp1 hp4
  have ow := outputLimbs_eq_one hp1 hp4
  constructor
  · unfold DimensionLayoutValid
    have hbyte : image.byteSize = 3408 := by
      rw [show image = Dim4.image from rfl]
      simp [Riscv.Image.byteSize, Dim4.image_code_len, Dim4.codeLen, Dim4.image_data_empty]
    have hk_sq : k * k ≤ 16 := Nat.mul_le_mul hk4 hk4
    refine ⟨?_, ?_, ?_⟩
    · rw [hbyte]; unfold Riscv.MAX_PROGRAM_BYTES; omega
    · unfold fixedSpaceBits inputBytes outputBytes WORD_BITS spaceBound
      rw [iw, show gammaNumerator = GAMMA_NUM from rfl, show gammaDenominator = GAMMA_DEN from rfl, ow, hbyte]; omega
    · unfold dimensionRegions riscvDimensionOutputBase inputBytes outputBytes fixedSpaceBits
        DIMENSION_INPUT_BASE WORD_BITS spaceBound Riscv.dataBase MEMORY_BYTES
      rw [iw, show gammaNumerator = GAMMA_NUM from rfl, show gammaDenominator = GAMMA_DEN from rfl, ow, hbyte,
        show image = Dim4.image from rfl, Dim4.image_data_empty]
      simp only [List.length_nil, Nat.sub_zero]; omega
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨hdet, hfit⟩ := input
    let regions := dimensionRegions p k Dim4.image SPACE_BITS GAMMA_NUM GAMMA_DEN
    let sb := scratchBase p k
    let s0 := riscvDimensionInitial p Dim4.image basis SPACE_BITS GAMMA_NUM GAMMA_DEN
    have hsb : SbOk p k sb := sbOk_of_layout ⟨hk, hk4⟩ hkp hp4
    have hperm : DimPerms p k regions := dimPerms_of_layout hk hkp hp4
    have hB_init : HasB s0 k (fun i j => basis i j) := hasB_initial basis ⟨hk, hk4⟩ hkp hp4 hfit
    have hpc0 : s0.pc = BitVec.ofNat 64 4096 := rfl
    have ha0 : s0.getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
      simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    have ha1 : s0.getReg .x11 = BitVec.ofNat 64 (outBase p k) := by
      simp [s0, riscvDimensionInitial, outBase, dimensionRegions, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    have ha2 : s0.getReg .x12 = BitVec.ofNat 64 k := by
      simp [s0, riscvDimensionInitial, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    have ha5 : s0.getReg .x15 = BitVec.ofNat 64 sb := by
      simp [s0, riscvDimensionInitial, sb, scratchBase, dimensionRegions, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne]
    obtain ⟨s1, r_tr, ps1, h23_1, h24_1, h25_1, h26_1, h27_1, hB1⟩ :=
      run_transpose (regions := regions) s0 ⟨hk, hk4⟩ hkp hp4 hsb hperm hpc0 ha0 ha1 ha2 ha5 hB_init
    let B0 : Fin k → Fin k → Int := fun i j => basis j i
    have hdet0 : (Matrix.of B0).det ≠ 0 := by
      have ht : Matrix.of B0 = basis.transpose := rfl
      rw [ht, Matrix.det_transpose]; exact hdet
    have hbits : riscvDimensionEntryBits p = 17 := by
      unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
      have hp1 : 1 ≤ p := by omega
      interval_cases p <;> decide
    have hdiag0 : ∀ i : Fin k, gramMat B0 i i < 2 ^ 36 := fun i => by
      have hterm : ∀ j : Fin k, B0 i j * B0 i j ≤ (2 ^ 17 - 1) ^ 2 := fun j => by
        have hm := hfit j i; rw [hbits] at hm
        have hb : -(2 ^ 17 - 1 : Int) ≤ basis j i ∧ basis j i ≤ 2 ^ 17 - 1 := by omega
        change basis j i * basis j i ≤ _; nlinarith
      have hsum : (∑ j : Fin k, B0 i j * B0 i j) ≤ k * (2 ^ 17 - 1) ^ 2 := by
        calc ∑ j : Fin k, B0 i j * B0 i j ≤ ∑ _j : Fin k, ((2 ^ 17 - 1 : Int) ^ 2) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = k * (2 ^ 17 - 1) ^ 2 := by simp
      change ∑ j : Fin k, B0 i j * B0 i j < 2 ^ 36
      have : (k : Int) ≤ 4 := by exact_mod_cast hk4
      nlinarith
    have hdecode : ∀ (sf : State) (r : Fin k),
        riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN sf r = (rdW sf (outAddr p k r.val)).toInt := by
      intro sf r
      simp [riscvDimensionOutput, ow, decodeSigned, rdW, outAddr, outBase]
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨sf, r_k1, hfetch, hx5, hx10, hout⟩ :=
        run_k1_fast (regions := regions) (p := p) (sb := sb) (B := B0) s1 ⟨by omega, hp4⟩ hsb hperm ps1 h24_1 h25_1 h26_1 hB1
      have hhalt := (r_tr.thenDo r_k1).halt_success (W := cycleBound) (by unfold cycleBound; omega) hfetch hx5 hx10
      refine ⟨hhalt.1, ?_, hhalt.2.2.trans (by unfold cycleBound; omega)⟩
      change HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN (Riscv.execute Dim4.image cycleBound s0 (some regions)).state)
      rw [hhalt.2.1]
      have hv0 : riscvDimensionOutput p 1 GAMMA_NUM GAMMA_DEN sf 0 = basis 0 0 := by
        rw [hdecode sf 0]; exact hout
      have hdet1 : basis.det = basis 0 0 := Matrix.det_fin_one basis
      refine ⟨?_, ?_, ?_⟩
      · intro hz; have := congrFun hz 0; rw [hv0] at this; exact hdet (hdet1.trans this)
      · refine ⟨fun _ => 1, fun i => ?_⟩
        have hi : i = 0 := Fin.eq_zero i
        subst hi; rw [hv0]; simp
      · unfold HermiteLengthBound squaredNorm
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hv0, hdet1]
        have hsq : Real.sqrt (((basis 0 0) ^ 2 : Int) : ℝ) = |(basis 0 0 : ℝ)| := by
          push_cast; exact Real.sqrt_sq_eq_abs _
        rw [hsq]
        have hr1 : ((1 : Nat) : ℝ)⁻¹ = 1 := by norm_num
        rw [hr1, Real.rpow_one]
        have : (1 : ℝ) ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by unfold GAMMA_NUM GAMMA_DEN; norm_num
        have : 0 ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
        nlinarith
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨s1', r_br, ps1', h23_1', h24_1', h25_1', h26_1', h27_1', hB1'⟩ :=
        run_k_ge2_branch (regions := regions) s1 ⟨hk2, hk4⟩ ps1 h23_1 h24_1 h25_1 h26_1 h27_1 hB1
      obtain ⟨B, s2, r_lll, ps2, h23_2, h24_2, h25_2, h26_2, h27_2, hB2, hlat, hdet_eq, hgs, hdiag, hred, hlov⟩ :=
        run_lll_outer (regions := regions) s1' ⟨hk2, hk4⟩ hkp hp4 hsb hperm ps1' h23_1' h24_1' h25_1' h26_1' h27_1' hB1' hdet0 hdiag0
      have hdetB : (Matrix.of B).det ≠ 0 := fun hz => by
        rw [hz] at hdet_eq; norm_num at hdet_eq; exact hdet0 (sq_eq_zero_iff.mp hdet_eq.symm)
      obtain ⟨bx, s3, r_en, ps3, hB3, hBX3, hbx_ne, hbx_bd, hregs3, hshort⟩ :=
        run_lll_done_and_enum (regions := regions) s2 ⟨hk2, hk4⟩ hkp hp4 hsb hperm ps2 h23_2 h24_2 h25_2 h26_2 h27_2 hB2 hdetB hgs hdiag hlov hred
      have hBbd : ∀ i j : Fin k, |B i j| < 2 ^ 19 := fun i j => by
        have hle : B i j ^ 2 ≤ gramMat B i i := by
          change B i j ^ 2 ≤ ∑ r : Fin k, B i r * B i r
          have hm : B i j * B i j ≤ ∑ r : Fin k, B i r * B i r :=
            Finset.single_le_sum (fun r _ => mul_self_nonneg (B i r)) (Finset.mem_univ j)
          nlinarith
        have hlt : B i j ^ 2 < (2 ^ 19 : Int) ^ 2 := by linarith [hdiag i]
        rw [abs_lt]; constructor <;> nlinarith
      obtain ⟨sf, r_out, hfetch, hx5, hx10, hout⟩ :=
        run_write_output_and_halt (regions := regions) s3 ⟨hk2, hk4⟩ hkp hp4 hsb hperm ps3
          ((hregs3 .x23 (by simp)).trans h23_2) ((hregs3 .x24 (by simp)).trans h24_2)
          ((hregs3 .x25 (by simp)).trans h25_2) ((hregs3 .x26 (by simp)).trans h26_2)
          ((hregs3 .x27 (by simp)).trans h27_2) hB3 hBX3 hBbd hbx_bd
      have r_all := (((r_tr.thenDo r_br).thenDo r_lll).thenDo r_en).thenDo r_out
      have hhalt := r_all.halt_success (W := cycleBound) (by unfold cycleBound; omega) hfetch hx5 hx10
      refine ⟨hhalt.1, ?_, hhalt.2.2.trans (by unfold cycleBound; omega)⟩
      change HermiteShortVector GAMMA_NUM GAMMA_DEN basis (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN (Riscv.execute Dim4.image cycleBound s0 (some regions)).state)
      rw [hhalt.2.1]
      let v : Vector k := fun r => ∑ j : Fin k, bx j * B j r
      have hv_eq : riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN sf = v := by
        funext r; rw [hdecode sf r]; exact hout r
      rw [hv_eq]
      have hq_eq : qform (gramMat B) bx = squaredNorm v := qform_gramMat_eq_sqNorm B bx
      have hdet_sq : (Matrix.of B).det ^ 2 = basis.det ^ 2 := by
        rw [hdet_eq]; have ht : Matrix.of B0 = basis.transpose := rfl; rw [ht, Matrix.det_transpose]
      refine ⟨?_, inLattice_of_sameRowLat hlat, ?_⟩
      · intro hv0
        have hqz : qform (gramMat B) bx = 0 := by rw [hq_eq, hv0]; simp [squaredNorm]
        have hpos := pos_qform_of_ne_zero B hdetB bx hbx_ne
        omega
      · apply hermite_bound_of_int ⟨hk2, hk4⟩
        by_cases h4 : k = 4
        · simp only [h4, ite_true] at hshort ⊢; rw [← hq_eq, ← hdet_sq]; exact hshort
        · by_cases h3 : k = 3
          · simp only [h3, ite_true] at hshort ⊢; rw [← hq_eq, ← hdet_sq]; exact hshort
          · simp only [h4, h3, ite_false] at hshort ⊢; rw [← hq_eq, ← hdet_sq]; exact hshort

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
