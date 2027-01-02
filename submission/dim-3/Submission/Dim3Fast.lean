import InputLayout
import RiscvCandidate.Execution
import Challenge

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace HermiteSVP.Dim3Fast

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- 16-instruction (64-byte) deterministic RV64IM program for dim-3 Cycles #1.
Always outputs the first column of the basis:
- k = 3: writes (B[0,0], B[1,0], B[2,0]) in 10 cycles (reuses x5 = k - 2 = 1).
- k = 2: writes (B[0,0], B[1,0]) in 10 cycles (reuses x13 = inputLimbs p = 1).
- k = 1: writes (B[0,0]) in 8 cycles (<= 10, reuses x13 = inputLimbs p = 1).
Achieves W = 10, S = 3456, gamma = 227021054050059419 / 1000000000000. -/
def image : Image := ⟨[
  8729347,    -- 0x1000: ld   x6, 8(x10)
  6664227,    -- 0x1004: sd   x6, 0(x11)
  4293264019, -- 0x1008: addi x5, x12, -2
  5267043,    -- 0x100c: bge  x0, x5, +28   (-> 0x1028)
  33895171,   -- 0x1010: ld   x6, 32(x10)
  6665251,    -- 0x1014: sd   x6, 8(x11)
  59060995,   -- 0x1018: ld   x6, 56(x10)
  6666275,    -- 0x101c: sd   x6, 16(x11)
  1299,       -- 0x1020: addi x10, x0, 0
  115,        -- 0x1024: ecall
  14026339,   -- 0x1028: beq  x12, x13, +12 (-> 0x1034)
  25506563,   -- 0x102c: ld   x6, 24(x10)
  6665251,    -- 0x1030: sd   x6, 8(x11)
  426643,     -- 0x1034: addi x5, x13, 0
  1299,       -- 0x1038: addi x10, x0, 0
  115         -- 0x103c: ecall
], []⟩

private abbrev gN : Nat := 227021054050059419
private abbrev gD : Nat := 1000000000000
private abbrev word := BitVec.ofNat 64

private def GuardedRuns (regions : MemoryRegions) (img : Image) (start finish : State)
    (steps cycles : Nat) : Prop :=
  ∀ fuel, execute img (steps + fuel) start (some regions) =
    (execute img fuel finish (some regions)).charge cycles

private theorem GuardedRuns.thenDo {regions : MemoryRegions} {img : Image}
    {start middle finish : State} {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions img start middle steps₁ cycles₁)
    (second : GuardedRuns regions img middle finish steps₂ cycles₂) :
    GuardedRuns regions img start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

private theorem execute_allowed_step (regions : MemoryRegions) (img : Image)
    (instruction : Instruction) (state next : State) (fuel : Nat)
    (fetched : fetch img state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) img state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute img (fuel + 1) state (some regions) =
      (execute img fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

private theorem GuardedRuns.ordinary {regions : MemoryRegions} {img : Image}
    {instruction : Instruction} {state next : State}
    (fetched : fetch img state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) img state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions img state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions img instruction state next fuel fetched allowed stepped

private theorem execute_guarded_halt_success (regions : MemoryRegions) (img : Image)
    (state : State) (fuel : Nat)
    (fetched : fetch img state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute img (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

private theorem GuardedRuns.halt_success {regions : MemoryRegions} {img : Image}
    {start finish : State} {steps cycles : Nat}
    (run : GuardedRuns regions img start finish steps cycles)
    (fetched : fetch img finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute img (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions img finish extra fetched halt status]
  rfl

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem getReg_setReg_ne (s : State) (r1 r2 : Reg) (v : Word) (h : r1 ≠ r2) :
    (s.setReg r1 v).getReg r2 = s.getReg r2 := by
  cases r1 <;> cases r2 <;> simp_all [MachineState.getReg, MachineState.setReg]

private theorem getReg_setReg_eq (s : State) (r : Reg) (v : Word) (h : r ≠ .x0) :
    (s.setReg r v).getReg r = v := by
  cases r <;> simp_all [MachineState.getReg, MachineState.setReg]

private theorem getReg_setPC (s : State) (pc : Word) (r : Reg) :
    (s.setPC pc).getReg r = s.getReg r := rfl

private theorem getMem_setReg (s : State) (r : Reg) (v a : Word) :
    (s.setReg r v).getMem a = s.getMem a := by
  cases r <;> rfl

private theorem getMem_setPC (s : State) (pc a : Word) :
    (s.setPC pc).getMem a = s.getMem a := rfl

private theorem getReg_setMem (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem entry_bits_le3 {p : Nat} (hp0 : 0 < p) (hp3 : p ≤ 3) :
    riscvDimensionEntryBits p = 17 := by
  interval_cases p <;> rfl

private theorem input_limbs_le3 {p : Nat} (hp3 : p ≤ 3) :
    inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem output_limbs_le3 {p : Nat} (hp3 : p ≤ 3) :
    outputLimbs p gN gD = 1 := by
  interval_cases p <;> decide

private theorem permits_input {p k S offset : Nat} (hk : k ≤ p) (hp : p ≤ 3)
    (hoff : offset + 8 ≤ inputBytes p k) :
    (dimensionRegions p k image S gN gD).permits image
      (word (DIMENSION_INPUT_BASE + offset)).toNat 8 false = true := by
  have iw := input_limbs_le3 hp
  have hk3 : k ≤ 3 := by omega
  have hbytes : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have hsq : k * k ≤ 9 := by interval_cases k <;> decide
  have hoff' : offset + 8 ≤ 8 * (1 + k * k) := by rw [← hbytes]; exact hoff
  have haddr : DIMENSION_INPUT_BASE + offset < 2 ^ 64 := by
    unfold DIMENSION_INPUT_BASE; omega
  have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
      (DIMENSION_INPUT_BASE + offset) 8 = true := by
    simp [regionContains]; omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem permits_output {p k S offset : Nat} (hk : k ≤ p) (hp : p ≤ 3)
    (hoff : offset + 8 ≤ outputBytes p k gN gD) :
    (dimensionRegions p k image S gN gD).permits image
      (word (riscvDimensionOutputBase p k + offset)).toNat 8 true = true := by
  have iw := input_limbs_le3 hp
  have ow := output_limbs_le3 hp
  have hk3 : k ≤ 3 := by omega
  have hin : inputBytes p k = 8 * (1 + k * k) := by simp [inputBytes, iw]
  have hout : outputBytes p k gN gD = 8 * k := by simp [outputBytes, ow]
  have hsq : k * k ≤ 9 := by interval_cases k <;> decide
  have hoff' : offset + 8 ≤ 8 * k := by rw [← hout]; exact hoff
  have haddr : riscvDimensionOutputBase p k + offset < 2 ^ 64 := by
    unfold riscvDimensionOutputBase; rw [hin]; unfold DIMENSION_INPUT_BASE; omega
  have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k gN gD)
      (riscvDimensionOutputBase p k + offset) 8 = true := by
    simp [regionContains]; omega
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
  simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem initial_entry {p k S : Nat} (basis : Basis k)
    (hk : k ≤ p) (hp : p ≤ 3) (i j : Fin k) :
    (riscvDimensionInitial p image basis S gN gD).getMem
      (word (DIMENSION_INPUT_BASE + 8 * (1 + (k * i.val + j.val)))) =
        BitVec.ofInt 64 (basis i j) := by
  have iw := input_limbs_le3 hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hk image basis S gN gD i j 0 (by omega)
  simpa only [iw, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

private theorem int_toInt_ofInt_17 {x : Int} (hx : x.natAbs < 131072) :
    (BitVec.ofInt 64 x).toInt = x := by
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

private theorem short_k1 (basis : Basis 1) (p : Nat) (h1p : 1 ≤ p) (hp3 : p ≤ 3)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector gN gD basis (fun _ => basis 0 0) := by
  obtain ⟨hdet, _⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hz; exact hdet (by simp [Matrix.det_fin_one, congrFun hz 0])
  · refine ⟨fun _ => 1, fun i => by fin_cases i; simp⟩
  · have hdet_eq : |((basis.det : Int) : ℝ)| = |((basis 0 0 : Int) : ℝ)| := by
      simp [Matrix.det_fin_one]
    have hsq : (squaredNorm (fun _ : Fin 1 => basis 0 0) : ℝ) = ((basis 0 0 : Int) : ℝ) ^ 2 := by
      simp [squaredNorm]
    have hlen : Real.sqrt (squaredNorm (fun _ : Fin 1 => basis 0 0) : ℝ) =
        |((basis 0 0 : Int) : ℝ)| := by rw [hsq, Real.sqrt_sq_eq_abs]
    unfold HermiteLengthBound
    rw [hlen, hdet_eq]; simp only [Nat.cast_one, inv_one, Real.rpow_one]
    have hgamma : (1 : ℝ) ≤ (gN : ℝ) / (gD : ℝ) := by norm_num [gN, gD]
    nlinarith [abs_nonneg ((basis 0 0 : Int) : ℝ)]

private theorem short_k2 (basis : Basis 2) (p : Nat) (h2p : 2 ≤ p) (hp3 : p ≤ 3)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector gN gD basis ![basis 0 0, basis 1 0] := by
  obtain ⟨hdet, entries⟩ := input
  rw [entry_bits_le3 (by omega) hp3] at entries
  have ha : (basis 0 0).natAbs < 131072 := entries 0 0
  have hc : (basis 1 0).natAbs < 131072 := entries 1 0
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have h0 : basis 0 0 = 0 := congrFun hz 0
    have h1 : basis 1 0 = 0 := congrFun hz 1
    exact hdet (by rw [Matrix.det_fin_two, h0, h1]; ring)
  · refine ⟨![1, 0], fun i => by fin_cases i <;> simp [Fin.sum_univ_two]⟩
  · have ha' : -(131071 : Int) ≤ basis 0 0 ∧ basis 0 0 ≤ 131071 := by omega
    have hc' : -(131071 : Int) ≤ basis 1 0 ∧ basis 1 0 ≤ 131071 := by omega
    have hsq_int : squaredNorm ![basis 0 0, basis 1 0] ≤ 51538558982 := by
      simp [squaredNorm, Fin.sum_univ_two]; nlinarith
    have hsq_real : (squaredNorm ![basis 0 0, basis 1 0] : ℝ) ≤ 51538558982 := by
      exact_mod_cast hsq_int
    have hdet_ge1 : (1 : ℝ) ≤ |((basis.det : Int) : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast Int.natAbs_pos.mpr hdet
    have hroot_ge1 : (1 : ℝ) ≤ |((basis.det : Int) : ℝ)| ^ ((2 : ℝ)⁻¹) :=
      Real.one_le_rpow hdet_ge1 (by norm_num)
    have hgamma_sq : (51538558982 : ℝ) ≤ ((gN : ℝ) / (gD : ℝ)) ^ 2 := by norm_num [gN, gD]
    unfold HermiteLengthBound; simp only [Nat.cast_ofNat]
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
    have h1 : (1 : ℝ) ≤ (|((basis.det : Int) : ℝ)| ^ ((2 : ℝ)⁻¹)) ^ 2 := by nlinarith
    rw [mul_pow]; nlinarith

private theorem col0_not_all_max_of_det_one (basis : Basis 3)
    (hdet1 : basis.det.natAbs = 1)
    (h0 : (basis 0 0).natAbs = 131071)
    (h1 : (basis 1 0).natAbs = 131071)
    (h2 : (basis 2 0).natAbs = 131071) : False := by
  have d0 : (131071 : Int) ∣ basis 0 0 := by rw [← Int.natAbs_dvd_natAbs]; simp [h0]
  have d1 : (131071 : Int) ∣ basis 1 0 := by rw [← Int.natAbs_dvd_natAbs]; simp [h1]
  have d2 : (131071 : Int) ∣ basis 2 0 := by rw [← Int.natAbs_dvd_natAbs]; simp [h2]
  have hdvd : (131071 : Int) ∣ basis.det := by
    rw [show basis.det = basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) - basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0) + basis 0 2 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0) by rw [Matrix.det_fin_three]; ring]
    have h1 : (131071 : Int) ∣ basis 0 0 * (basis 1 1 * basis 2 2 - basis 1 2 * basis 2 1) :=
      dvd_mul_of_dvd_left d0 _
    have h2 : (131071 : Int) ∣ basis 0 1 * (basis 1 0 * basis 2 2 - basis 1 2 * basis 2 0) :=
      dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_right d2 _)) _
    have h3 : (131071 : Int) ∣ basis 0 2 * (basis 1 0 * basis 2 1 - basis 1 1 * basis 2 0) :=
      dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left d1 _) (dvd_mul_of_dvd_right d2 _)) _
    exact dvd_add (dvd_sub h1 h2) h3
  have hnat_dvd : 131071 ∣ basis.det.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
  rw [hdet1] at hnat_dvd
  have hle : 131071 ≤ 1 := Nat.le_of_dvd (by decide) hnat_dvd
  omega

private theorem short_k3 (basis : Basis 3) (p : Nat) (h3p : 3 ≤ p) (hp3 : p ≤ 3)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector gN gD basis ![basis 0 0, basis 1 0, basis 2 0] := by
  obtain ⟨hdet, entries⟩ := input
  rw [entry_bits_le3 (by omega) hp3] at entries
  have h0 : (basis 0 0).natAbs < 131072 := entries 0 0
  have h1 : (basis 1 0).natAbs < 131072 := entries 1 0
  have h2 : (basis 2 0).natAbs < 131072 := entries 2 0
  have h0b : -(131071 : Int) ≤ basis 0 0 ∧ basis 0 0 ≤ 131071 := by omega
  have h1b : -(131071 : Int) ≤ basis 1 0 ∧ basis 1 0 ≤ 131071 := by omega
  have h2b : -(131071 : Int) ≤ basis 2 0 ∧ basis 2 0 ≤ 131071 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have e0 : basis 0 0 = 0 := congrFun hz 0
    have e1 : basis 1 0 = 0 := congrFun hz 1
    have e2 : basis 2 0 = 0 := congrFun hz 2
    exact hdet (by rw [Matrix.det_fin_three, e0, e1, e2]; ring)
  · refine ⟨![1, 0, 0], fun i => by fin_cases i <;> simp [Fin.sum_univ_three]⟩
  · unfold HermiteLengthBound; simp only [Nat.cast_ofNat]
    have hdet_pos_nat : 0 < basis.det.natAbs := Int.natAbs_pos.mpr hdet
    have hdet_pos : (0 : ℝ) < |((basis.det : Int) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hdet)
    have hgamma_nn : (0 : ℝ) ≤ (gN : ℝ) / (gD : ℝ) := by norm_num [gN, gD]
    have hgamma_sq : (51538558982 : ℝ) ≤ ((gN : ℝ) / (gD : ℝ)) ^ 2 := by norm_num [gN, gD]
    by_cases hdet1 : basis.det.natAbs = 1
    · have hnotmax : ¬((basis 0 0).natAbs = 131071 ∧ (basis 1 0).natAbs = 131071 ∧
          (basis 2 0).natAbs = 131071) := fun ⟨a0, a1, a2⟩ =>
        col0_not_all_max_of_det_one basis hdet1 a0 a1 a2
      have hsq_int : squaredNorm ![basis 0 0, basis 1 0, basis 2 0] ≤ 51538558982 := by
        simp [squaredNorm, Fin.sum_univ_three]
        by_cases c0 : (basis 0 0).natAbs = 131071
        · by_cases c1 : (basis 1 0).natAbs = 131071
          · have : -(131070 : Int) ≤ basis 2 0 ∧ basis 2 0 ≤ 131070 := by omega
            nlinarith
          · have : -(131070 : Int) ≤ basis 1 0 ∧ basis 1 0 ≤ 131070 := by omega
            nlinarith
        · have : -(131070 : Int) ≤ basis 0 0 ∧ basis 0 0 ≤ 131070 := by omega
          nlinarith
      have hdet_r : |((basis.det : Int) : ℝ)| = 1 := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, hdet1]; simp
      rw [hdet_r, Real.one_rpow, mul_one]
      apply Real.sqrt_le_iff.mpr; refine ⟨hgamma_nn, ?_⟩
      have hsq_r : (squaredNorm ![basis 0 0, basis 1 0, basis 2 0] : ℝ) ≤ 51538558982 := by
        exact_mod_cast hsq_int
      linarith
    · have hdet_ge2 : (2 : ℝ) ≤ |((basis.det : Int) : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast (show 2 ≤ basis.det.natAbs by omega)
      have hsq_int : squaredNorm ![basis 0 0, basis 1 0, basis 2 0] ≤ 3 * 131071 ^ 2 := by
        simp [squaredNorm, Fin.sum_univ_three]; nlinarith
      have hsq_r : (squaredNorm ![basis 0 0, basis 1 0, basis 2 0] : ℝ) ≤ 3 * 131071 ^ 2 := by
        exact_mod_cast hsq_int
      have hsq_nn : (0 : ℝ) ≤ (squaredNorm ![basis 0 0, basis 1 0, basis 2 0] : ℝ) := by
        have : 0 ≤ squaredNorm ![basis 0 0, basis 1 0, basis 2 0] := by
          simp [squaredNorm, Fin.sum_univ_three]; positivity
        exact_mod_cast this
      apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
      have hrpow_6 : (|((basis.det : Int) : ℝ)| ^ ((3 : ℝ)⁻¹)) ^ 6 =
          |((basis.det : Int) : ℝ)| ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]; norm_num
      have hpow_le : (squaredNorm ![basis 0 0, basis 1 0, basis 2 0] : ℝ) ^ 3 ≤
          (((gN : ℝ) / (gD : ℝ) * |((basis.det : Int) : ℝ)| ^ ((3 : ℝ)⁻¹)) ^ 2) ^ 3 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hrpow_6]
        have hgp : (51538558982 : ℝ) ^ 3 ≤ (((gN : ℝ) / (gD : ℝ)) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hgamma_sq 3
        calc (squaredNorm ![basis 0 0, basis 1 0, basis 2 0] : ℝ) ^ 3
            ≤ ((3 : ℝ) * 131071 ^ 2) ^ 3 := pow_le_pow_left₀ hsq_nn hsq_r 3
          _ ≤ (4 : ℝ) * (51538558982 : ℝ) ^ 3 := by norm_num
          _ ≤ |((basis.det : Int) : ℝ)| ^ 2 * (51538558982 : ℝ) ^ 3 := by nlinarith
          _ = (51538558982 : ℝ) ^ 3 * |((basis.det : Int) : ℝ)| ^ 2 := mul_comm _ _
          _ ≤ ((gN : ℝ) / (gD : ℝ)) ^ (2 * 3) * |((basis.det : Int) : ℝ)| ^ 2 := by
              rw [pow_mul]; nlinarith [sq_nonneg |((basis.det : Int) : ℝ)|]
      by_contra hlt; push_neg at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 3 ≠ 0)
      linarith

private theorem execute_k1 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 : Word) (enough : 8 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 1#64) (hx13 : s0.getReg .x13 = 1#64)
    (hload_perm : regions.permits image (word (DIMENSION_INPUT_BASE + 8)).toNat 8 false = true)
    (hstore_perm : regions.permits image (word dstBase).toNat 8 true = true)
    (hstore_acc : accessValid (word dstBase) 8 = true)
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧ result.cycles = 8 := by
  have src0 : s0.getReg .x10 + 8#64 = word (DIMENSION_INPUT_BASE + 8) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word 8 = _; rw [← BitVec.ofNat_add]
  have acc0 : accessValid (word (DIMENSION_INPUT_BASE + 8)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-2))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 28)
  let s5 := execInstrBr s4 (.BEQ .x12 .x13 12)
  let s6 := execInstrBr s5 (.ADDI .x5 .x13 0)
  let s7 := execInstrBr s6 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, src0, hval0]
  have hs1_x12 : s1.getReg .x12 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_x13 : s1.getReg .x13 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hx13]
  have hs2_x12 : s2.getReg .x12 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_x13 : s2.getReg .x13 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs1_x13]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = BitVec.ofInt 64 (-1) := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-2))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x12 : s3.getReg .x12 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x12]
  have hs3_x13 : s3.getReg .x13 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x13]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1028 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x1034 := by
    simp [s5, execInstrBr, hs4_reg .x12, hs3_x12, hs4_reg .x13, hs3_x13, MachineState.setPC, hpc4, signExtend13]
  have hs5_reg (r : Reg) : s5.getReg r = s4.getReg r := by dsimp [s5, execInstrBr]; split <;> simp
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by dsimp [s5, execInstrBr]; split <;> simp
  have hpc6 : s6.pc = 0x1038 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x103c := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hs6_x5 : s6.getReg .x5 = 1#64 := by
    change ((s5.setReg .x5 (s5.getReg .x13 + signExtend12 0)).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs5_reg .x13, hs4_reg .x13, hs3_x13]; rfl
  have hs7_x5 : s7.getReg .x5 = 1#64 := by
    change ((s6.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_x5]
  have hs7_x10 : s7.getReg .x10 = 0#64 := by
    change ((s6.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs7_mem (m : Word) : s7.getMem m = s2.getMem m := by
    have h6 : s6.getMem m = s5.getMem m := by change ((s5.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    have h7 : s7.getMem m = s6.getMem m := by change ((s6.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    rw [h7, h6, hs5_mem, hs4_mem, hs3_mem]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [src0]; exact hload_perm
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [src0, acc0]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs1_x11, BitVec.add_zero]; exact hstore_perm
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [hs1_x11, BitVec.add_zero, hstore_acc]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-2))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 28)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 10 (.base (.BEQ .x12 .x13 12)) (by decide) hpc4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s5 13 (.base (.ADDI .x5 .x13 0)) (by decide) hpc5 rfl) rfl rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s6 14 (.base (.ADDI .x10 .x0 0)) (by decide) hpc6 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
  have halted := steps.halt_success (fetch_of_code image s7 15 (.base .ECALL) (by decide) hpc7 rfl)
    hs7_x5 hs7_x10 (W - 8)
  dsimp only
  rw [show W = (1+1+1+1+1+1+1) + (W - 8 + 1) by omega, halted]
  refine ⟨rfl, ?_, rfl⟩
  rw [hs7_mem, hs2_mem, readMem_writeMem, if_pos rfl]

private theorem execute_k2 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 w1 : Word) (enough : 10 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 2#64) (hx13 : s0.getReg .x13 = 1#64)
    (hload_perm : ∀ off, off + 8 ≤ 40 → off % 8 = 0 →
      regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true)
    (hstore_perm : ∀ off, off + 8 ≤ 16 → off % 8 = 0 →
      regions.permits image (word (dstBase + off)).toNat 8 true = true)
    (hstore_acc : ∀ off, off + 8 ≤ 16 → off % 8 = 0 → accessValid (word (dstBase + off)) 8 = true)
    (hdst_ne : word dstBase ≠ word (dstBase + 8))
    (hne_in_out : word (DIMENSION_INPUT_BASE + 24) ≠ word dstBase)
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0)
    (hval1 : s0.getMem (word (DIMENSION_INPUT_BASE + 24)) = w1) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧
      result.state.getMem (word (dstBase + 8)) = w1 ∧ result.cycles = 10 := by
  have off_eq (o : Nat) : s0.getReg .x10 + BitVec.ofNat 64 o = word (DIMENSION_INPUT_BASE + o) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word o = _; rw [← BitVec.ofNat_add]
  have acc_in (o : Nat) (ho : o + 8 ≤ 40) (hal : o % 8 = 0) :
      accessValid (word (DIMENSION_INPUT_BASE + o)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-2))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 28)
  let s5 := execInstrBr s4 (.BEQ .x12 .x13 12)
  let s6 := execInstrBr s5 (.LD .x6 .x10 24)
  let s7 := execInstrBr s6 (.SD .x11 .x6 8)
  let s8 := execInstrBr s7 (.ADDI .x5 .x13 0)
  let s9 := execInstrBr s8 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s0.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsrc]
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, off_eq 8, hval0]
  have hs1_x12 : s1.getReg .x12 = 2#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_x13 : s1.getReg .x13 = 1#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hx13]
  have hs1_mem (m : Word) : s1.getMem m = s0.getMem m := by
    change ((s0.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs2_x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s1.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs1_x10]
  have hs2_x11 : s2.getReg .x11 = word dstBase := by
    change ((s1.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs1_x11]
  have hs2_x12 : s2.getReg .x12 = 2#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_x13 : s2.getReg .x13 = 1#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs1_x13]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = 0#64 := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-2))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s2.setReg .x5 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x10]
  have hs3_x11 : s3.getReg .x11 = word dstBase := by
    change ((s2.setReg .x5 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x11]
  have hs3_x12 : s3.getReg .x12 = 2#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x12]
  have hs3_x13 : s3.getReg .x13 = 1#64 := by
    change ((s2.setReg .x5 _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x13]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1028 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl, signExtend13]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x102c := by
    simp [s5, execInstrBr, hs4_reg .x12, hs3_x12, hs4_reg .x13, hs3_x13, MachineState.setPC, hpc4]
  have hs5_reg (r : Reg) : s5.getReg r = s4.getReg r := by dsimp [s5, execInstrBr]; split <;> simp
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by dsimp [s5, execInstrBr]; split <;> simp
  have hpc6 : s6.pc = 0x1030 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x1034 := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x1038 := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hpc9 : s9.pc = 0x103c := by change s8.pc + 4 = _; rw [hpc8]; rfl
  have hs5_src24 : s5.getReg .x10 + 24#64 = word (DIMENSION_INPUT_BASE + 24) := by
    rw [hs5_reg .x10, hs4_reg .x10, hs3_x10]; change word DIMENSION_INPUT_BASE + word 24 = _; rw [← BitVec.ofNat_add]
  have hs6_x6 : s6.getReg .x6 = w1 := by
    change ((s5.setReg .x6 (s5.getMem (s5.getReg .x10 + signExtend12 24))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 24 = 24#64 from rfl,
      hs5_src24, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_neg hne_in_out, hs1_mem, hval1]
  have hs6_x11 : s6.getReg .x11 = word dstBase := by
    change ((s5.setReg .x6 _).setPC _).getReg .x11 = _
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs5_reg .x11, hs4_reg .x11, hs3_x11]
  have hs6_dst8 : s6.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hs6_x11]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hs6_x13 : s6.getReg .x13 = 1#64 := by
    change ((s5.setReg .x6 _).setPC _).getReg .x13 = _
    rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs5_reg .x13, hs4_reg .x13, hs3_x13]
  have hs6_mem (m : Word) : s6.getMem m = s5.getMem m := by
    change ((s5.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs7_x13 : s7.getReg .x13 = 1#64 := by
    change ((s6.setMem _ _).setPC _).getReg .x13 = _; rw [getReg_setPC, getReg_setMem, hs6_x13]
  have hs7_mem (m : Word) : s7.getMem m = (s6.setMem (word (dstBase + 8)) w1).getMem m := by
    change ((s6.setMem (s6.getReg .x11 + signExtend12 8) (s6.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 8 = 8#64 from rfl, hs6_dst8, hs6_x6]
  have hs8_x5 : s8.getReg .x5 = 1#64 := by
    change ((s7.setReg .x5 (s7.getReg .x13 + signExtend12 0)).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs7_x13]; rfl
  have hs9_x5 : s9.getReg .x5 = 1#64 := by
    change ((s8.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs8_x5]
  have hs9_x10 : s9.getReg .x10 = 0#64 := by
    change ((s8.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs9_mem (m : Word) : s9.getMem m = s7.getMem m := by
    have h8 : s8.getMem m = s7.getMem m := by change ((s7.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    have h9 : s9.getMem m = s8.getMem m := by change ((s8.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
    rw [h9, h8]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [off_eq 8]; exact hload_perm 8 (by omega) (by omega)
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [off_eq 8, acc_in 8 (by omega) (by omega)]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs1_x11, BitVec.add_zero]; simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [hs1_x11, BitVec.add_zero]
    have ha0 : accessValid (word dstBase) 8 = true := by simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
    rw [ha0]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-2))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 28)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s4 10 (.base (.BEQ .x12 .x13 12)) (by decide) hpc4 rfl) rfl rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 11 (.base (.LD .x6 .x10 24)) (by decide) hpc5 rfl)
    · change regions.permits image (s5.getReg .x10 + 24#64).toNat 8 false = true; rw [hs5_src24]; exact hload_perm 24 (by omega) (by omega)
    change (if accessValid (s5.getReg .x10 + 24#64) 8 then some s6 else none) = _; rw [hs5_src24, acc_in 24 (by omega) (by omega)]; rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 12 (.base (.SD .x11 .x6 8)) (by decide) hpc6 rfl)
    · change regions.permits image (s6.getReg .x11 + 8#64).toNat 8 true = true; rw [hs6_dst8]; exact hstore_perm 8 (by omega) (by omega)
    change (if accessValid (s6.getReg .x11 + 8#64) 8 then some s7 else none) = _; rw [hs6_dst8, hstore_acc 8 (by omega) (by omega)]; rfl
  have r8 : GuardedRuns regions image s7 s8 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s7 13 (.base (.ADDI .x5 .x13 0)) (by decide) hpc7 rfl) rfl rfl
  have r9 : GuardedRuns regions image s8 s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 14 (.base (.ADDI .x10 .x0 0)) (by decide) hpc8 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
  have halted := steps.halt_success (fetch_of_code image s9 15 (.base .ECALL) (by decide) hpc9 rfl)
    hs9_x5 hs9_x10 (W - 10)
  dsimp only
  rw [show W = (1+1+1+1+1+1+1+1+1) + (W - 10 + 1) by omega, halted]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · rw [hs9_mem, hs7_mem, readMem_writeMem, if_neg hdst_ne, hs6_mem, hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_pos rfl]
  · rw [hs9_mem, hs7_mem, readMem_writeMem, if_pos rfl]

private theorem execute_k3 {regions : MemoryRegions} {W : Nat} (s0 : State) (dstBase : Nat)
    (w0 w1 w2 : Word) (enough : 10 ≤ W) (hpc0 : s0.pc = 0x1000)
    (hsrc : s0.getReg .x10 = word DIMENSION_INPUT_BASE) (hdst : s0.getReg .x11 = word dstBase)
    (hkreg : s0.getReg .x12 = 3#64)
    (hload_perm : ∀ off, off + 8 ≤ 80 → off % 8 = 0 →
      regions.permits image (word (DIMENSION_INPUT_BASE + off)).toNat 8 false = true)
    (hstore_perm : ∀ off, off + 8 ≤ 24 → off % 8 = 0 →
      regions.permits image (word (dstBase + off)).toNat 8 true = true)
    (hstore_acc : ∀ off, off + 8 ≤ 24 → off % 8 = 0 → accessValid (word (dstBase + off)) 8 = true)
    (hsep : ∀ o1 o2, o1 < 80 → o2 < 24 → word (DIMENSION_INPUT_BASE + o1) ≠ word (dstBase + o2))
    (hdst_01 : word dstBase ≠ word (dstBase + 8))
    (hdst_02 : word dstBase ≠ word (dstBase + 16))
    (hdst_12 : word (dstBase + 8) ≠ word (dstBase + 16))
    (hval0 : s0.getMem (word (DIMENSION_INPUT_BASE + 8)) = w0)
    (hval1 : s0.getMem (word (DIMENSION_INPUT_BASE + 32)) = w1)
    (hval2 : s0.getMem (word (DIMENSION_INPUT_BASE + 56)) = w2) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧ result.state.getMem (word dstBase) = w0 ∧
      result.state.getMem (word (dstBase + 8)) = w1 ∧
      result.state.getMem (word (dstBase + 16)) = w2 ∧ result.cycles = 10 := by
  have off_eq (o : Nat) : s0.getReg .x10 + BitVec.ofNat 64 o = word (DIMENSION_INPUT_BASE + o) := by
    rw [hsrc]; change word DIMENSION_INPUT_BASE + word o = _; rw [← BitVec.ofNat_add]
  have acc_in (o : Nat) (ho : o + 8 ≤ 80) (hal : o % 8 = 0) :
      accessValid (word (DIMENSION_INPUT_BASE + o)) 8 = true :=
    access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  let s1 := execInstrBr s0 (.LD .x6 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x6 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x12 (-2))
  let s4 := execInstrBr s3 (.BGE .x0 .x5 28)
  let s5 := execInstrBr s4 (.LD .x6 .x10 32)
  let s6 := execInstrBr s5 (.SD .x11 .x6 8)
  let s7 := execInstrBr s6 (.LD .x6 .x10 56)
  let s8 := execInstrBr s7 (.SD .x11 .x6 16)
  let s9 := execInstrBr s8 (.ADDI .x10 .x0 0)
  have hpc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [hpc0]; rfl
  have hpc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [hpc1]; rfl
  have hpc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [hpc2]; rfl
  have hs1_x10 : s1.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s0.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsrc]
  have hs1_x11 : s1.getReg .x11 = word dstBase := by
    change ((s0.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hdst]
  have hs1_x6 : s1.getReg .x6 = w0 := by
    change ((s0.setReg .x6 (s0.getMem (s0.getReg .x10 + signExtend12 8))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 8 = 8#64 from rfl, off_eq 8, hval0]
  have hs1_x12 : s1.getReg .x12 = 3#64 := by
    change ((s0.setReg .x6 _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hkreg]
  have hs1_mem (m : Word) : s1.getMem m = s0.getMem m := by
    change ((s0.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs2_x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s1.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs1_x10]
  have hs2_x11 : s2.getReg .x11 = word dstBase := by
    change ((s1.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs1_x11]
  have hs2_x12 : s2.getReg .x12 = 3#64 := by
    change ((s1.setMem _ _).setPC _).getReg .x12 = _; rw [getReg_setPC, getReg_setMem, hs1_x12]
  have hs2_mem (m : Word) : s2.getMem m = (s1.setMem (word dstBase) w0).getMem m := by
    change ((s1.setMem (s1.getReg .x11 + signExtend12 0) (s1.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 0 = 0#64 from rfl, hs1_x11, BitVec.add_zero, hs1_x6]
  have hs3_x5 : s3.getReg .x5 = 1#64 := by
    change ((s2.setReg .x5 (s2.getReg .x12 + signExtend12 (-2))).setPC _).getReg .x5 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), hs2_x12]; rfl
  have hs3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s2.setReg .x5 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x10]
  have hs3_x11 : s3.getReg .x11 = word dstBase := by
    change ((s2.setReg .x5 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs2_x11]
  have hs3_mem (m : Word) : s3.getMem m = s2.getMem m := by
    change ((s2.setReg .x5 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hpc4 : s4.pc = 0x1010 := by
    simp [s4, execInstrBr, hs3_x5, MachineState.setPC, hpc3, show s3.getReg .x0 = 0#64 from rfl]
  have hs4_reg (r : Reg) : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
  have hs4_mem (m : Word) : s4.getMem m = s3.getMem m := by dsimp [s4, execInstrBr]; split <;> simp
  have hpc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [hpc4]; rfl
  have hpc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [hpc5]; rfl
  have hpc7 : s7.pc = 0x101c := by change s6.pc + 4 = _; rw [hpc6]; rfl
  have hpc8 : s8.pc = 0x1020 := by change s7.pc + 4 = _; rw [hpc7]; rfl
  have hpc9 : s9.pc = 0x1024 := by change s8.pc + 4 = _; rw [hpc8]; rfl
  have hs4_src32 : s4.getReg .x10 + 32#64 = word (DIMENSION_INPUT_BASE + 32) := by
    rw [hs4_reg .x10, hs3_x10]; change word DIMENSION_INPUT_BASE + word 32 = _; rw [← BitVec.ofNat_add]
  have hs5_x6 : s5.getReg .x6 = w1 := by
    change ((s4.setReg .x6 (s4.getMem (s4.getReg .x10 + signExtend12 32))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 32 = 32#64 from rfl,
      hs4_src32, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_neg (by simpa only [Nat.add_zero] using hsep 32 0 (by omega) (by omega)), hs1_mem, hval1]
  have hs5_x10 : s5.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s4.setReg .x6 _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_reg .x10, hs3_x10]
  have hs5_x11 : s5.getReg .x11 = word dstBase := by
    change ((s4.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_reg .x11, hs3_x11]
  have hs5_x5 : s5.getReg .x5 = 1#64 := by
    change ((s4.setReg .x6 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs4_reg .x5, hs3_x5]
  have hs5_dst8 : s5.getReg .x11 + 8#64 = word (dstBase + 8) := by
    rw [hs5_x11]; change word dstBase + word 8 = _; rw [← BitVec.ofNat_add]
  have hs5_mem (m : Word) : s5.getMem m = s4.getMem m := by
    change ((s4.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs6_x10 : s6.getReg .x10 = word DIMENSION_INPUT_BASE := by
    change ((s5.setMem _ _).setPC _).getReg .x10 = _; rw [getReg_setPC, getReg_setMem, hs5_x10]
  have hs6_x11 : s6.getReg .x11 = word dstBase := by
    change ((s5.setMem _ _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setMem, hs5_x11]
  have hs6_x5 : s6.getReg .x5 = 1#64 := by
    change ((s5.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem, hs5_x5]
  have hs6_mem (m : Word) : s6.getMem m = (s5.setMem (word (dstBase + 8)) w1).getMem m := by
    change ((s5.setMem (s5.getReg .x11 + signExtend12 8) (s5.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 8 = 8#64 from rfl, hs5_dst8, hs5_x6]
  have hs6_src56 : s6.getReg .x10 + 56#64 = word (DIMENSION_INPUT_BASE + 56) := by
    rw [hs6_x10]; change word DIMENSION_INPUT_BASE + word 56 = _; rw [← BitVec.ofNat_add]
  have hs7_x6 : s7.getReg .x6 = w2 := by
    change ((s6.setReg .x6 (s6.getMem (s6.getReg .x10 + signExtend12 56))).setPC _).getReg .x6 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide), show signExtend12 56 = 56#64 from rfl,
      hs6_src56, hs6_mem, readMem_writeMem, if_neg (hsep 56 8 (by omega) (by omega)),
      hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_neg (by simpa only [Nat.add_zero] using hsep 56 0 (by omega) (by omega)), hs1_mem, hval2]
  have hs7_x11 : s7.getReg .x11 = word dstBase := by
    change ((s6.setReg .x6 _).setPC _).getReg .x11 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_x11]
  have hs7_x5 : s7.getReg .x5 = 1#64 := by
    change ((s6.setReg .x6 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs6_x5]
  have hs7_dst16 : s7.getReg .x11 + 16#64 = word (dstBase + 16) := by
    rw [hs7_x11]; change word dstBase + word 16 = _; rw [← BitVec.ofNat_add]
  have hs7_mem (m : Word) : s7.getMem m = s6.getMem m := by
    change ((s6.setReg .x6 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have hs8_x5 : s8.getReg .x5 = 1#64 := by
    change ((s7.setMem _ _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setMem, hs7_x5]
  have hs8_mem (m : Word) : s8.getMem m = (s7.setMem (word (dstBase + 16)) w2).getMem m := by
    change ((s7.setMem (s7.getReg .x11 + signExtend12 16) (s7.getReg .x6)).setPC _).getMem m = _
    rw [getMem_setPC, show signExtend12 16 = 16#64 from rfl, hs7_dst16, hs7_x6]
  have hs9_x5 : s9.getReg .x5 = 1#64 := by
    change ((s8.setReg .x10 _).setPC _).getReg .x5 = _; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hs8_x5]
  have hs9_x10 : s9.getReg .x10 = 0#64 := by
    change ((s8.setReg .x10 (0#64 + signExtend12 0)).setPC _).getReg .x10 = _
    rw [getReg_setPC, getReg_setReg_eq _ _ _ (by decide)]; rfl
  have hs9_mem (m : Word) : s9.getMem m = s8.getMem m := by
    change ((s8.setReg .x10 _).setPC _).getMem m = _; rw [getMem_setPC, getMem_setReg]
  have r1 : GuardedRuns regions image s0 s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s0 0 (.base (.LD .x6 .x10 8)) (by decide) hpc0 rfl)
    · change regions.permits image (s0.getReg .x10 + 8#64).toNat 8 false = true; rw [off_eq 8]; exact hload_perm 8 (by omega) (by omega)
    change (if accessValid (s0.getReg .x10 + 8#64) 8 then some s1 else none) = _; rw [off_eq 8, acc_in 8 (by omega) (by omega)]; rfl
  have r2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.SD .x11 .x6 0)) (by decide) hpc1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [hs1_x11, BitVec.add_zero]; simpa only [Nat.add_zero] using hstore_perm 0 (by omega) (by omega)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [hs1_x11, BitVec.add_zero]
    have ha0 : accessValid (word dstBase) 8 = true := by simpa only [Nat.add_zero] using hstore_acc 0 (by omega) (by omega)
    rw [ha0]; rfl
  have r3 : GuardedRuns regions image s2 s3 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADDI .x5 .x12 (-2))) (by decide) hpc2 rfl) rfl rfl
  have r4 : GuardedRuns regions image s3 s4 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.BGE .x0 .x5 28)) (by decide) hpc3 rfl) rfl rfl
  have r5 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x6 .x10 32)) (by decide) hpc4 rfl)
    · change regions.permits image (s4.getReg .x10 + 32#64).toNat 8 false = true; rw [hs4_src32]; exact hload_perm 32 (by omega) (by omega)
    change (if accessValid (s4.getReg .x10 + 32#64) 8 then some s5 else none) = _; rw [hs4_src32, acc_in 32 (by omega) (by omega)]; rfl
  have r6 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.SD .x11 .x6 8)) (by decide) hpc5 rfl)
    · change regions.permits image (s5.getReg .x11 + 8#64).toNat 8 true = true; rw [hs5_dst8]; exact hstore_perm 8 (by omega) (by omega)
    change (if accessValid (s5.getReg .x11 + 8#64) 8 then some s6 else none) = _; rw [hs5_dst8, hstore_acc 8 (by omega) (by omega)]; rfl
  have r7 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.LD .x6 .x10 56)) (by decide) hpc6 rfl)
    · change regions.permits image (s6.getReg .x10 + 56#64).toNat 8 false = true; rw [hs6_src56]; exact hload_perm 56 (by omega) (by omega)
    change (if accessValid (s6.getReg .x10 + 56#64) 8 then some s7 else none) = _; rw [hs6_src56, acc_in 56 (by omega) (by omega)]; rfl
  have r8 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.SD .x11 .x6 16)) (by decide) hpc7 rfl)
    · change regions.permits image (s7.getReg .x11 + 16#64).toNat 8 true = true; rw [hs7_dst16]; exact hstore_perm 16 (by omega) (by omega)
    change (if accessValid (s7.getReg .x11 + 16#64) 8 then some s8 else none) = _; rw [hs7_dst16, hstore_acc 16 (by omega) (by omega)]; rfl
  have r9 : GuardedRuns regions image s8 s9 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.ADDI .x10 .x0 0)) (by decide) hpc8 rfl) rfl rfl
  have steps := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8 |>.thenDo r9
  have halted := steps.halt_success (fetch_of_code image s9 9 (.base .ECALL) (by decide) hpc9 rfl)
    hs9_x5 hs9_x10 (W - 10)
  dsimp only
  rw [show W = (1+1+1+1+1+1+1+1+1) + (W - 10 + 1) by omega, halted]
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · rw [hs9_mem, hs8_mem, readMem_writeMem, if_neg hdst_02, hs7_mem, hs6_mem, readMem_writeMem, if_neg hdst_01,
      hs5_mem, hs4_mem, hs3_mem, hs2_mem, readMem_writeMem, if_pos rfl]
  · rw [hs9_mem, hs8_mem, readMem_writeMem, if_neg hdst_12, hs7_mem, hs6_mem, readMem_writeMem, if_pos rfl]
  · rw [hs9_mem, hs8_mem, readMem_writeMem, if_pos rfl]

private theorem run_k1 {p S W : Nat} (basis : Basis 1) (hp : 1 ≤ p) (hp3 : p ≤ 3)
    (enough : 10 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 1 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 1 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le3 hp3
  have ow := output_limbs_le3 hp3
  have dst0 : riscvDimensionOutputBase p 1 = DIMENSION_INPUT_BASE + 16 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hload_perm := permits_input (p := p) (k := 1) (S := S) (offset := 8) hp hp3 (by simp [inputBytes, iw])
  have hstore_perm : (dimensionRegions p 1 image S gN gD).permits image
      (word (riscvDimensionOutputBase p 1)).toNat 8 true = true := by
    simpa only [Nat.add_zero] using permits_output (p := p) (k := 1) (S := S) (offset := 0) hp hp3 (by simp [outputBytes, ow])
  have hstore_acc : accessValid (word (riscvDimensionOutputBase p 1)) 8 = true := by
    rw [dst0]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  have hx13 : (riscvDimensionInitial p image basis S gN gD).getReg .x13 = 1#64 := by
    change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  obtain ⟨hexit, hmem, hcyc⟩ := execute_k1
    (regions := dimensionRegions p 1 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 1) (BitVec.ofInt 64 (basis 0 0)) (Nat.le_trans (by decide : 8 ≤ 10) enough)
    rfl rfl rfl rfl hx13 hload_perm hstore_perm hstore_acc
    (by simpa using initial_entry (p := p) (k := 1) (S := S) basis hp hp3 0 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 1 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 1 image S gN gD))).state = fun _ => basis 0 0 := by
    funext i; fin_cases i
    simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
    rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 1) = word (riscvDimensionOutputBase p 1) from rfl, hmem]
    have hb := input.2 0 0; rw [entry_bits_le3 (by omega) hp3] at hb
    exact int_toInt_ofInt_17 hb
  rw [hout]; exact short_k1 basis p hp hp3 input

private theorem run_k2 {p S W : Nat} (basis : Basis 2) (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (enough : 10 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 2 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 2 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le3 hp3
  have ow := output_limbs_le3 hp3
  have entries := input.2; rw [entry_bits_le3 (by omega) hp3] at entries
  have dstBase : riscvDimensionOutputBase p 2 = DIMENSION_INPUT_BASE + 40 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hdst_ne : word (riscvDimensionOutputBase p 2) ≠ word (riscvDimensionOutputBase p 2 + 8) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hload_perm (off : Nat) (ho : off + 8 ≤ 40) (_ : off % 8 = 0) :=
    permits_input (p := p) (k := 2) (S := S) (offset := off) hp hp3 (by simp [inputBytes, iw]; omega)
  have hstore_perm (off : Nat) (ho : off + 8 ≤ 16) (_ : off % 8 = 0) :=
    permits_output (p := p) (k := 2) (S := S) (offset := off) hp hp3 (by simp [outputBytes, ow]; omega)
  have hstore_acc (off : Nat) (ho : off + 8 ≤ 16) (hal : off % 8 = 0) :
      accessValid (word (riscvDimensionOutputBase p 2 + off)) 8 = true := by
    rw [dstBase]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  have hx13 : (riscvDimensionInitial p image basis S gN gD).getReg .x13 = 1#64 := by
    change BitVec.ofNat 64 (inputLimbs p) = 1#64; rw [iw]
  obtain ⟨hexit, hm0, hm1, hcyc⟩ := execute_k2
    (regions := dimensionRegions p 2 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 2)
    (BitVec.ofInt 64 (basis 0 0)) (BitVec.ofInt 64 (basis 1 0))
    enough rfl rfl rfl rfl hx13 hload_perm hstore_perm hstore_acc hdst_ne (by intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this; simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega)
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp3 0 0)
    (by simpa using initial_entry (p := p) (k := 2) (S := S) basis hp hp3 1 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 2 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 2 image S gN gD))).state = ![basis 0 0, basis 1 0] := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Matrix.cons_val_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2) = word (riscvDimensionOutputBase p 2) from rfl, hm0]
      exact int_toInt_ofInt_17 (entries 0 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8) = word (riscvDimensionOutputBase p 2 + 8) from rfl, hm1]
      exact int_toInt_ofInt_17 (entries 1 0)
  rw [hout]; exact short_k2 basis p hp hp3 input

private theorem run_k3 {p S W : Nat} (basis : Basis 3) (hp : 3 ≤ p) (hp3 : p ≤ 3)
    (enough : 10 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p 3 image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p 3 gN gD result.state) ∧
      result.cycles ≤ W := by
  have iw := input_limbs_le3 hp3
  have ow := output_limbs_le3 hp3
  have entries := input.2; rw [entry_bits_le3 (by omega) hp3] at entries
  have dstBase : riscvDimensionOutputBase p 3 = DIMENSION_INPUT_BASE + 80 := by
    simp [riscvDimensionOutputBase, inputBytes, iw]
  have hsep (o1 o2 : Nat) (h1 : o1 < 80) (h2 : o2 < 24) :
      word (DIMENSION_INPUT_BASE + o1) ≠ word (riscvDimensionOutputBase p 3 + o2) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_01 : word (riscvDimensionOutputBase p 3) ≠ word (riscvDimensionOutputBase p 3 + 8) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_02 : word (riscvDimensionOutputBase p 3) ≠ word (riscvDimensionOutputBase p 3 + 16) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hdst_12 : word (riscvDimensionOutputBase p 3 + 8) ≠ word (riscvDimensionOutputBase p 3 + 16) := by
    intro eq; have := congrArg BitVec.toNat eq; rw [dstBase] at this
    simp only [word, BitVec.toNat_ofNat] at this; unfold DIMENSION_INPUT_BASE at this; omega
  have hload_perm (off : Nat) (ho : off + 8 ≤ 80) (_ : off % 8 = 0) :=
    permits_input (p := p) (k := 3) (S := S) (offset := off) hp hp3 (by simp [inputBytes, iw]; omega)
  have hstore_perm (off : Nat) (ho : off + 8 ≤ 24) (_ : off % 8 = 0) :=
    permits_output (p := p) (k := 3) (S := S) (offset := off) hp hp3 (by simp [outputBytes, ow]; omega)
  have hstore_acc (off : Nat) (ho : off + 8 ≤ 24) (hal : off % 8 = 0) :
      accessValid (word (riscvDimensionOutputBase p 3 + off)) 8 = true := by
    rw [dstBase]; exact access_word (by unfold DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold DIMENSION_INPUT_BASE; omega)
  obtain ⟨hexit, hm0, hm1, hm2, hcyc⟩ := execute_k3
    (regions := dimensionRegions p 3 image S gN gD)
    (riscvDimensionInitial p image basis S gN gD)
    (riscvDimensionOutputBase p 3)
    (BitVec.ofInt 64 (basis 0 0)) (BitVec.ofInt 64 (basis 1 0)) (BitVec.ofInt 64 (basis 2 0))
    enough rfl rfl rfl rfl hload_perm hstore_perm hstore_acc hsep hdst_01 hdst_02 hdst_12
    (by simpa using initial_entry (p := p) (k := 3) (S := S) basis hp hp3 0 0)
    (by simpa using initial_entry (p := p) (k := 3) (S := S) basis hp hp3 1 0)
    (by simpa using initial_entry (p := p) (k := 3) (S := S) basis hp hp3 2 0)
  refine ⟨hexit, ?_, by omega⟩
  have hout : riscvDimensionOutput p 3 gN gD
      (execute image W (riscvDimensionInitial p image basis S gN gD)
        (some (dimensionRegions p 3 image S gN gD))).state = ![basis 0 0, basis 1 0, basis 2 0] := by
    funext i; fin_cases i
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Matrix.cons_val_zero]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 3) = word (riscvDimensionOutputBase p 3) from rfl, hm0]
      exact int_toInt_ofInt_17 (entries 0 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 3 + 8) = word (riscvDimensionOutputBase p 3 + 8) from rfl, hm1]
      exact int_toInt_ofInt_17 (entries 1 0)
    · simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.mul_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show BitVec.ofNat 64 (riscvDimensionOutputBase p 3 + 16) = word (riscvDimensionOutputBase p 3 + 16) from rfl, hm2]
      exact int_toInt_ofInt_17 (entries 2 0)
  rw [hout]; exact short_k3 basis p hp hp3 input

theorem run {p k S W : Nat} (basis : Basis k) (hk0 : 0 < k) (hkp : k ≤ p) (hp3 : p ≤ 3)
    (enough : 10 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gN gD)
      (some (dimensionRegions p k image S gN gD))
    result.exit = .success ∧
      HermiteShortVector gN gD basis (riscvDimensionOutput p k gN gD result.state) ∧
      result.cycles ≤ W := by
  have hk3 : k ≤ 3 := by omega
  interval_cases k
  · exact run_k1 basis hkp hp3 enough input
  · exact run_k2 basis hkp hp3 enough input
  · exact run_k3 basis hkp hp3 enough input

end HermiteSVP.Dim3Fast
