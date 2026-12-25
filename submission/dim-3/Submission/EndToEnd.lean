import Submission.Exec3D

/-!
# End-to-End Deterministic RV64IM Proofs for `k = 1`, `k = 2`, and `k = 3` (`dim-3`)

Connects `riscvDimensionInitial`, the entry dispatcher (`indices 0..27` and `122..132`),
`gauss2d_spec`, `outer_loop_spec`, and the shared store/halt epilogue (`indices 133..138`)
to produce exact `execute image cycleBoundVal ...` proofs for all `1 ≤ k ≤ p ≤ 3`.
-/

namespace HermiteSVP.Dim3

open Riscv RiscvZkvm.Rv64

@[simp] private theorem getReg_setMem_eq (s : State) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := rfl

/-! ## Address & Epilogue Store/Halt Helpers -/

private theorem out_addr_add {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (off : Nat) (hoff : off ≤ 2) :
    BitVec.ofNat 64 (riscvDimensionOutputBase p k) + signExtend12 (BitVec.ofNat 12 (8 * off)) =
      BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * off) := by
  have iw := input_limbs_le3 (by omega : 1 ≤ p) hp
  unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
  rw [iw]
  interval_cases p <;> interval_cases k <;> interval_cases off <;> decide

private theorem out_addr_ne {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (hne : i ≠ j) :
    BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i) ≠
      BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * j) := by
  have iw := input_limbs_le3 (by omega : 1 ≤ p) hp
  unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
  rw [iw]
  interval_cases p <;> interval_cases k <;> interval_cases i <;> interval_cases j <;>
    first | exact absurd rfl hne | decide

private theorem in_addr_add (off : Nat) (hoff : off ≤ 9) :
    BitVec.ofNat 64 DIMENSION_INPUT_BASE + signExtend12 (BitVec.ofNat 12 (8 * off)) =
      BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * off) := by
  unfold DIMENSION_INPUT_BASE
  interval_cases off <;> decide

private theorem decode_output_single {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (s : State) (i : Fin k) (val : Int) (hfit : Fits64 val)
    (hmem : s.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * i.val)) = W64 val) :
    riscvDimensionOutput p k gammaNum gammaDen s i = val := by
  have ow := output_limbs_le3 (by omega : 1 ≤ p) hp
  unfold riscvDimensionOutput
  rw [ow]
  simp only [decodeSigned, Nat.mul_one, Nat.add_zero]
  rw [hmem, toInt_W64 hfit]

/-- Shared tail `indices 135..138`: store `x18` at `output[0]`, set `t0=1, a0=0`, ready for `ECALL`. -/
private theorem exec_store1_ready {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    {s : State} {x0 : Int}
    (hpc : s.pc = pcAt 135)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p k))
    (hx18 : s.getReg .x18 = W64 x0) :
    let regions := dimensionRegions p k image spaceBoundVal gammaNum gammaDen
    ∃ s', GuardedRuns regions s s' 3 3 ∧
      s'.pc = pcAt 138 ∧
      s'.getReg .x5 = 1#64 ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * 0)) = W64 x0 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * 0) → s'.getMem a = s.getMem a) := by
  dsimp only
  set regions := dimensionRegions p k image spaceBoundVal gammaNum gammaDen
  have hok0 := output_store_ok hk hkp hp 0 hk
  have haddr0 : s.getReg .x11 + signExtend12 (0 : BitVec 12) =
      BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * 0) := by
    rw [ha1]; exact out_addr_add hk hkp hp 0 (by decide)
  have r1 := step_sd (regions := regions) (s := s) (idx := 135) (by decide) hpc rfl haddr0 hok0.1 hok0.2
  set s1 := (s.setMem (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * 0)) (s.getReg .x18)).setPC (pcAt 136)
  obtain ⟨s2, r2, p2, h2_5, h2_r, h2_m⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s1) (idx := 136) (by decide) rfl rfl (getReg_x0_eq s1))
  obtain ⟨s3, r3, p3, h3_10, h3_r, h3_m⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s2) (idx := 137) (by decide) p2 rfl (getReg_x0_eq s2))
  refine ⟨s3, r1.thenDo r2 |>.thenDo r3, p3, ?_, ?_, ?_, ?_⟩
  · rw [h3_r .x5 (by decide), h2_5]; decide
  · rw [h3_10]; decide
  · rw [h3_m, h2_m]; simp [s1, hx18]
  · intro a hne; rw [h3_m, h2_m]
    simp only [s1, MachineState.getMem_setPC]
    exact MachineState.getMem_setMem_ne hne

private theorem halt_from_138 {regions : MemoryRegions} {s0 sEnd : State} {steps cycles : Nat}
    (hrun : GuardedRuns regions s0 sEnd steps cycles)
    (hpc : sEnd.pc = pcAt 138) (ht0 : sEnd.getReg .x5 = 1#64) (ha0 : sEnd.getReg .x10 = 0#64)
    (hst : steps ≤ cycles) (hcyc : cycles + 1 ≤ cycleBoundVal) :
    execute image cycleBoundVal s0 (some regions) =
      { exit := .success, state := sEnd, cycles := cycles + 1 } := by
  have hextra : steps + ((cycleBoundVal - steps - 1) + 1) = cycleBoundVal := by omega
  rw [← hextra]
  exact hrun.halt_success (fetch_at sEnd 138 (by decide) hpc (.base .ECALL) rfl) ht0 ha0 _

/-! ## Initial State Register Lemmas -/

private theorem init_pc {p k : Nat} (B : Basis k) :
    (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen).pc = pcAt 0 := rfl

private theorem init_a0 {p k : Nat} (B : Basis k) :
    (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen).getReg .x10 =
      BitVec.ofNat 64 DIMENSION_INPUT_BASE := by
  simp [riscvDimensionInitial]

private theorem init_a1 {p k : Nat} (B : Basis k) :
    (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen).getReg .x11 =
      BitVec.ofNat 64 (riscvDimensionOutputBase p k) := by
  simp [riscvDimensionInitial, dimensionRegions]

private theorem init_a2 {p k : Nat} (B : Basis k) :
    (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen).getReg .x12 =
      BitVec.ofNat 64 k := by
  simp [riscvDimensionInitial]

private theorem init_zero_reg {p k : Nat} (B : Basis k) (r : Reg)
    (hr : r ≠ .x2 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16) :
    (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen).getReg r = 0#64 := by
  simp only [riscvDimensionInitial, getReg_setReg_ite, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1,
    hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2, false_and, ↓reduceIte]
  cases r <;> rfl

private theorem lift_ld_step {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg}
    {off : BitVec 12} {addr : Word}
    (hidx : idx < 182) (hrd : rd ≠ .x0) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = addr)
    (hperm : regions.permits image addr.toNat 8 false = true)
    (hacc : accessValid addr 8 = true) :
    ∃ s', GuardedRuns regions s s' 1 1 ∧ s'.pc = pcAt (idx + 1) ∧
      s'.getReg rd = s.getMem addr ∧
      (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
      (∀ a, s'.getMem a = s.getMem a) :=
  lift_reg_step hrd (step_ld hidx hpc hexp haddr hperm hacc)

/-! ## Case `k = 1` (`1 ≤ p ≤ 3`, 7 cycles!) -/

theorem run_k1 {p : Nat} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) (B : Basis 1)
    (hB : RiscvDimensionInput p B) :
    let result := execute image cycleBoundVal
      (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen)
      (some (dimensionRegions p 1 image spaceBoundVal gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen B (riscvDimensionOutput p 1 gammaNum gammaDen result.state) ∧
    result.cycles ≤ cycleBoundVal := by
  dsimp only
  set regions := dimensionRegions p 1 image spaceBoundVal gammaNum gammaDen
  set s0 := riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen
  have hok0 := input_load_ok (p := p) (k := 1) (by decide) hp1 hp3 0 (by decide)
  have haddr0 : s0.getReg .x10 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * 1) := by
    rw [init_a0]; exact in_addr_add 1 (by decide)
  obtain ⟨s1, r0, p1, h1_18, h1_r, _⟩ :=
    lift_ld_step (regions := regions) (by decide) (by decide) (init_pc B) rfl haddr0 hok0.1 hok0.2
  have h1_18' : s1.getReg .x18 = W64 (B 0 0) := by
    rw [h1_18]; simpa using initial_entry_mem (p := p) (k := 1) (by decide) hp1 hp3 B 0 0
  obtain ⟨s2, r1, p2, h2_5, h2_r, _⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s1) (idx := 1) (by decide) p1 rfl (getReg_x0_eq s1))
  have hcond : (s2.getReg .x12 == s2.getReg .x5) = true := by
    rw [h2_r .x12 (by decide), h1_r .x12 (by decide), init_a2, h2_5]; decide
  have r2 := step_beq_true (regions := regions) (s := s2) (idx := 2) (by decide) p2 rfl hcond
    (show pcAt 2 + signExtend13 532 = pcAt 135 by decide)
  set s3 := s2.setPC (pcAt 135)
  have h3_a1 : s3.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p 1) := by
    simp only [s3, MachineState.getReg_setPC]
    rw [h2_r .x11 (by decide), h1_r .x11 (by decide), init_a1]
  have h3_18 : s3.getReg .x18 = W64 (B 0 0) := by
    simp only [s3, MachineState.getReg_setPC]; rw [h2_r .x18 (by decide), h1_18']
  obtain ⟨sEnd, rTail, pEnd, ht0, ha0, hmem0, _⟩ :=
    exec_store1_ready (p := p) (k := 1) (by decide) hp1 hp3 rfl h3_a1 h3_18
  have hexec := halt_from_138 (r0.thenDo r1 |>.thenDo r2 |>.thenDo rTail) pEnd ht0 ha0
    (by decide) (by decide)
  rw [hexec]
  have hfit : Fits64 (B 0 0) := by
    have := abs_le.mp (entry_abs_le_131071 (by decide) hp1 hp3 hB 0 0)
    exact ⟨by omega, by omega⟩
  have hout : riscvDimensionOutput p 1 gammaNum gammaDen sEnd = fun _ => B 0 0 := by
    funext i; fin_cases i
    exact decode_output_single (by decide) hp1 hp3 sEnd 0 (B 0 0) hfit hmem0
  refine ⟨rfl, ?_, by unfold cycleBoundVal; simp⟩
  rw [hout]
  have hne0 : B 0 0 ≠ 0 := by simpa [det_fin1] using hB.1
  refine ⟨?_, ?_, ?_⟩
  · intro h0; exact hne0 (congrFun h0 0)
  · refine ⟨fun _ => 1, fun i => ?_⟩; fin_cases i; simp
  · apply hermiteLengthBound_k1
    simp [squaredNorm]

/-! ## Case `k = 2` (`2 ≤ p ≤ 3`, `≤ 1334` cycles!) -/

theorem run_k2 {p : Nat} (hp2 : 2 ≤ p) (hp3 : p ≤ 3) (B : Basis 2)
    (hB : RiscvDimensionInput p B) :
    let result := execute image cycleBoundVal
      (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen)
      (some (dimensionRegions p 2 image spaceBoundVal gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen B (riscvDimensionOutput p 2 gammaNum gammaDen result.state) ∧
    result.cycles ≤ cycleBoundVal := by
  dsimp only
  set regions := dimensionRegions p 2 image spaceBoundVal gammaNum gammaDen
  set s0 := riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen
  -- Entry dispatch `0..4 -> 122`
  have hok0 := input_load_ok (p := p) (k := 2) (by decide) hp2 hp3 0 (by decide)
  have haddr0 : s0.getReg .x10 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * 1) := by
    rw [init_a0]; exact in_addr_add 1 (by decide)
  obtain ⟨s1, r0, p1, h1_18, h1_r, h1_m⟩ :=
    lift_ld_step (regions := regions) (by decide) (by decide) (init_pc B) rfl haddr0 hok0.1 hok0.2
  obtain ⟨s2, r1, p2, h2_5, h2_r, h2_m⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s1) (idx := 1) (by decide) p1 rfl (getReg_x0_eq s1))
  have hbeq1 : (s2.getReg .x12 == s2.getReg .x5) = false := by
    rw [h2_r .x12 (by decide), h1_r .x12 (by decide), init_a2, h2_5]; decide
  have r2 := step_beq_false (regions := regions) (s := s2) (idx := 2) (by decide) p2 rfl hbeq1
  set s3 := s2.setPC (pcAt 3)
  obtain ⟨s4, r3, p4, h4_5, h4_r, h4_m⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s3) (idx := 3) (by decide) rfl rfl (getReg_x0_eq s3))
  have hbeq2 : (s4.getReg .x12 == s4.getReg .x5) = true := by
    rw [h4_r .x12 (by decide)]
    simp only [s3, MachineState.getReg_setPC]
    rw [h2_r .x12 (by decide), h1_r .x12 (by decide), init_a2, h4_5]; decide
  have r4 := step_beq_true (regions := regions) (s := s4) (idx := 4) (by decide) p4 rfl hbeq2
    (show pcAt 4 + signExtend13 472 = pcAt 122 by decide)
  set s5 := s4.setPC (pcAt 122)
  have hs5_reg (r : Reg) (hr : r ≠ .x18 ∧ r ≠ .x5) : s5.getReg r = s0.getReg r := by
    simp only [s5, MachineState.getReg_setPC]
    rw [h4_r r hr.2]; simp only [s3, MachineState.getReg_setPC]
    rw [h2_r r hr.2, h1_r r hr.1]
  have hs5_mem (a : Word) : s5.getMem a = s0.getMem a := by
    simp only [s5, MachineState.getMem_setPC]; rw [h4_m]; simp only [s3, MachineState.getMem_setPC]; rw [h2_m, h1_m]
  have hs5_18 : s5.getReg .x18 = W64 (B 0 0) := by
    simp only [s5, MachineState.getReg_setPC]
    rw [h4_r .x18 (by decide)]; simp only [s3, MachineState.getReg_setPC]
    rw [h2_r .x18 (by decide), h1_18]
    simpa using initial_entry_mem (p := p) (k := 2) (by decide) hp2 hp3 B 0 0
  -- Load remaining 3 entries `122..124`
  have hok1 := input_load_ok (p := p) (k := 2) (by decide) hp2 hp3 1 (by decide)
  have hok2 := input_load_ok (p := p) (k := 2) (by decide) hp2 hp3 2 (by decide)
  have hok3 := input_load_ok (p := p) (k := 2) (by decide) hp2 hp3 3 (by decide)
  obtain ⟨s6, r5, p6, h6_21, h6_r, h6_m⟩ := lift_ld_step (regions := regions) (s := s5) (idx := 122)
    (by decide) (by decide) rfl rfl (by rw [hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 2 (by decide)) hok1.1 hok1.2
  obtain ⟨s7, r6, p7, h7_19, h7_r, h7_m⟩ := lift_ld_step (regions := regions) (s := s6) (idx := 123)
    (by decide) (by decide) p6 rfl (by rw [h6_r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 3 (by decide)) hok2.1 hok2.2
  obtain ⟨s8, r7, p8, h8_22, h8_r, h8_m⟩ := lift_ld_step (regions := regions) (s := s7) (idx := 124)
    (by decide) (by decide) p7 rfl (by rw [h7_r .x10 (by decide), h6_r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 4 (by decide)) hok3.1 hok3.2
  have hs8_other (r : Reg) (hr : r ≠ .x21 ∧ r ≠ .x19 ∧ r ≠ .x22) : s8.getReg r = s5.getReg r := by
    rw [h8_r r hr.2.2, h7_r r hr.2.1, h6_r r hr.1]
  have hs8_mem (a : Word) : s8.getMem a = s0.getMem a := by rw [h8_m, h7_m, h6_m, hs5_mem]
  have hv1x : s8.getReg .x18 = W64 (col2 B 0).1 := (hs8_other .x18 (by decide)).trans hs5_18
  have hv1y : s8.getReg .x19 = W64 (col2 B 0).2.1 := by
    rw [h8_r .x19 (by decide), h7_19, h6_m, hs5_mem]
    simpa [col2] using initial_entry_mem (p := p) (k := 2) (by decide) hp2 hp3 B 1 0
  have hv1z : s8.getReg .x20 = W64 (col2 B 0).2.2 := by
    rw [hs8_other .x20 (by decide), hs5_reg .x20 (by decide), init_zero_reg B .x20 (by decide)]; rfl
  have hv2x : s8.getReg .x21 = W64 (col2 B 1).1 := by
    rw [h8_r .x21 (by decide), h7_r .x21 (by decide), h6_21, hs5_mem]
    simpa [col2] using initial_entry_mem (p := p) (k := 2) (by decide) hp2 hp3 B 0 1
  have hv2y : s8.getReg .x22 = W64 (col2 B 1).2.1 := by
    rw [h8_22, h7_m, h6_m, hs5_mem]
    simpa [col2] using initial_entry_mem (p := p) (k := 2) (by decide) hp2 hp3 B 1 1
  have hv2z : s8.getReg .x23 = W64 (col2 B 1).2.2 := by
    rw [hs8_other .x23 (by decide), hs5_reg .x23 (by decide), init_zero_reg B .x23 (by decide)]; rfl
  -- Compute initial norms `n1` (`125..127`) and `n2` (`128..130`), then `jal gauss2d` (`131`)
  obtain ⟨t1, q1, pt1, ht1_8, ht1_r, ht1_m⟩ := lift_reg_step (by decide)
    (step_mul (regions := regions) (s := s8) (idx := 125) (by decide) p8 rfl hv1x hv1x)
  obtain ⟨t2, q2, pt2, ht2_30, ht2_r, ht2_m⟩ := lift_reg_step (by decide)
    (step_mul (regions := regions) (s := t1) (idx := 126) (by decide) pt1 rfl
      ((ht1_r .x19 (by decide)).trans hv1y) ((ht1_r .x19 (by decide)).trans hv1y))
  obtain ⟨t3, q3, pt3, ht3_8, ht3_r, ht3_m⟩ := lift_reg_step (by decide)
    (step_add (regions := regions) (s := t2) (idx := 127) (by decide) pt2 rfl
      ((ht2_r .x8 (by decide)).trans ht1_8) ht2_30)
  obtain ⟨t4, q4, pt4, ht4_9, ht4_r, ht4_m⟩ := lift_reg_step (by decide)
    (step_mul (regions := regions) (s := t3) (idx := 128) (by decide) pt3 rfl
      ((ht3_r .x21 (by decide)).trans ((ht2_r .x21 (by decide)).trans ((ht1_r .x21 (by decide)).trans hv2x)))
      ((ht3_r .x21 (by decide)).trans ((ht2_r .x21 (by decide)).trans ((ht1_r .x21 (by decide)).trans hv2x))))
  obtain ⟨t5, q5, pt5, ht5_30, ht5_r, ht5_m⟩ := lift_reg_step (by decide)
    (step_mul (regions := regions) (s := t4) (idx := 129) (by decide) pt4 rfl
      ((ht4_r .x22 (by decide)).trans ((ht3_r .x22 (by decide)).trans ((ht2_r .x22 (by decide)).trans ((ht1_r .x22 (by decide)).trans hv2y))))
      ((ht4_r .x22 (by decide)).trans ((ht3_r .x22 (by decide)).trans ((ht2_r .x22 (by decide)).trans ((ht1_r .x22 (by decide)).trans hv2y)))))
  obtain ⟨t6, q6, pt6, ht6_9, ht6_r, ht6_m⟩ := lift_reg_step (by decide)
    (step_add (regions := regions) (s := t5) (idx := 130) (by decide) pt5 rfl
      ((ht5_r .x9 (by decide)).trans ht4_9) ht5_30)
  obtain ⟨t7, q7, pt7, ht7_ra, ht7_r, ht7_m⟩ := lift_reg_step (by decide)
    (step_jal (regions := regions) (s := t6) (idx := 131) (by decide) pt6 rfl
      (show pcAt 131 + signExtend21 32 = pcAt 139 by decide))
  have ht7_other (r : Reg) (hr : r ≠ .x1 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x30) : t7.getReg r = s8.getReg r := by
    rw [ht7_r r hr.1, ht6_r r hr.2.2.1, ht5_r r hr.2.2.2, ht4_r r hr.2.2.1,
        ht3_r r hr.2.1, ht2_r r hr.2.2.2, ht1_r r hr.2.1]
  have ht7_mem (a : Word) : t7.getMem a = s0.getMem a := by
    rw [ht7_m, ht6_m, ht5_m, ht4_m, ht3_m, ht2_m, ht1_m, hs8_mem]
  have ht7_n1 : t7.getReg .x8 = W64 (norm3 (col2 B 0)) := by
    rw [ht7_r .x8 (by decide), ht6_r .x8 (by decide), ht5_r .x8 (by decide), ht4_r .x8 (by decide), ht3_8]
    simp [col2, norm3, dot3, W64_mul, W64_add]
  have ht7_n2 : t7.getReg .x9 = W64 (norm3 (col2 B 1)) := by
    rw [ht7_r .x9 (by decide), ht6_9]
    simp [col2, norm3, dot3, W64_mul, W64_add]
  have hf_g2 : BasisFrame t7 (pcAt 139) (BitVec.ofNat 64 (riscvDimensionOutputBase p 2))
      (col2 B 0) (col2 B 1) vzero (norm3 (col2 B 0)) (norm3 (col2 B 1)) 0 s0.getMem :=
    ⟨pt7,
     (ht7_other .x11 (by decide)).trans ((hs8_other .x11 (by decide)).trans ((hs5_reg .x11 (by decide)).trans (init_a1 B))),
     (ht7_other .x18 (by decide)).trans hv1x,
     (ht7_other .x19 (by decide)).trans hv1y,
     (ht7_other .x20 (by decide)).trans hv1z,
     (ht7_other .x21 (by decide)).trans hv2x,
     (ht7_other .x22 (by decide)).trans hv2y,
     (ht7_other .x23 (by decide)).trans hv2z,
     by rw [ht7_other .x24 (by decide), hs8_other .x24 (by decide), hs5_reg .x24 (by decide), init_zero_reg B .x24 (by decide)]; rfl,
     by rw [ht7_other .x25 (by decide), hs8_other .x25 (by decide), hs5_reg .x25 (by decide), init_zero_reg B .x25 (by decide)]; rfl,
     by rw [ht7_other .x26 (by decide), hs8_other .x26 (by decide), hs5_reg .x26 (by decide), init_zero_reg B .x26 (by decide)]; rfl,
     ht7_n1, ht7_n2,
     by rw [ht7_other .x27 (by decide), hs8_other .x27 (by decide), hs5_reg .x27 (by decide), init_zero_reg B .x27 (by decide)]; rfl,
     ht7_mem⟩
  have hpos_span : ∀ u1 u2, SameSpan2 (col2 B 0) (col2 B 1) u1 u2 → 0 < norm3 u1 ∧ 0 < norm3 u2 := by
    intro u1 u2 hsp
    have hgr : norm3 u1 * norm3 u2 - dot3 u1 u2 ^ 2 = B.det ^ 2 := by
      rw [hsp.gram2_eq, gram2_eq_det2_sq]
    have hdet2 : 0 < B.det ^ 2 := sq_pos_of_ne_zero hB.1
    have h1 := norm3_nonneg u1
    have h2 := norm3_nonneg u2
    constructor
    · by_contra hle; have h0 : norm3 u1 = 0 := by omega
      rw [h0, zero_mul] at hgr; nlinarith [sq_nonneg (dot3 u1 u2)]
    · by_contra hle; have h0 : norm3 u2 = 0 := by omega
      rw [h0, mul_zero] at hgr; nlinarith [sq_nonneg (dot3 u1 u2)]
  obtain ⟨hn0_pos, hn1_pos⟩ := hpos_span _ _ (SameSpan2.refl _ _)
  have hn0_le := norm3_col2_le_M0 hp2 hp3 hB 0
  have hn1_le := norm3_col2_le_M0 hp2 hp3 hB 1
  obtain ⟨sG, u1, u2, G, kS, st_g, cyc_g, hr_g, hfG, hspan, hu1_pos, hu12, _, _,
          hg12, h3pow, _, hG_le, hst_g, hcyc_g⟩ :=
    gauss2d_spec (regions := regions) (retIdx := 132) (by decide) hf_g2 ht7_ra
      hn0_pos hn1_pos hn0_le hn1_le false (by simp) hpos_span
  have hkS_le : kS ≤ 22 := by
    have hlt : (3 : Int) ^ kS < 3 ^ 23 := by
      have h1 : (3 : Int) ^ kS ≤ M0_max := by
        have hpos : (0 : Int) ≤ (3 : Int) ^ kS := pow_nonneg (by norm_num) _
        have : (3 : Int) ^ kS ≤ (3 : Int) ^ kS * norm3 u1 := by nlinarith
        omega
      exact lt_of_le_of_lt h1 pow3_23_gt_M0
    by_contra hge
    have hpow : (3 : Int) ^ 23 ≤ (3 : Int) ^ kS := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hG_bound : G ≤ 24 := by simp at hG_le; omega
  -- `132: JAL .x0 8 -> store_2 (134)` + `134: SD y` + `135..138: store1 + ECALL`
  have r_j2 := step_j (regions := regions) (s := sG) (idx := 132) (by decide) hfG.pc_eq rfl
    (show pcAt 132 + signExtend21 8 = pcAt 134 by decide)
  set sSt2 := sG.setPC (pcAt 134)
  have hok_o1 := output_store_ok (p := p) (k := 2) (by decide) hp2 hp3 1 (by decide)
  have haddr_o1 : sSt2.getReg .x11 + signExtend12 (8 : BitVec 12) =
      BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8 * 1) := by
    simp only [sSt2, MachineState.getReg_setPC, hfG.a1_eq]
    exact out_addr_add (by decide) hp2 hp3 1 (by decide)
  have r_sd1 := step_sd (regions := regions) (s := sSt2) (idx := 134) (by decide) rfl rfl haddr_o1 hok_o1.1 hok_o1.2
  set sSt1 := (sSt2.setMem (BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8 * 1)) (sSt2.getReg .x19)).setPC (pcAt 135)
  obtain ⟨sEnd, rTail, pEnd, ht0, ha0, hmem0, hmem_other⟩ :=
    exec_store1_ready (p := p) (k := 2) (by decide) hp2 hp3 (s := sSt1) (x0 := u1.1)
      rfl (by simp [sSt1, sSt2, hfG.a1_eq]) (by simp [sSt1, sSt2, hfG.v1x])
  have hmem1 : sEnd.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase p 2 + 8 * 1)) = W64 u1.2.1 := by
    rw [hmem_other _ (out_addr_ne (by decide) hp2 hp3 (i := 1) (j := 0) (by decide) (by decide) (by decide))]
    simp [sSt1, sSt2, hfG.v1y]
  have hpre_load : GuardedRuns regions s0 t7 15 19 :=
    r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
      |>.thenDo q1 |>.thenDo q2 |>.thenDo q3 |>.thenDo q4 |>.thenDo q5 |>.thenDo q6 |>.thenDo q7
  have hfull : GuardedRuns regions s0 sEnd (15 + st_g + 1 + 1 + 3) (19 + cyc_g + 1 + 1 + 3) :=
    hpre_load.thenDo hr_g |>.thenDo r_j2 |>.thenDo r_sd1 |>.thenDo rTail
  have hcyc_ok : (19 + cyc_g + 1 + 1 + 3) + 1 ≤ cycleBoundVal := by unfold cycleBoundVal; omega
  have hexec := halt_from_138 hfull pEnd ht0 ha0 (by omega) hcyc_ok
  rw [hexec]
  have hu1_M0 : norm3 u1 ≤ M0_max := by
    have : (1 : Int) ≤ (3 : Int) ^ kS := one_le_pow₀ (by norm_num)
    have hmax : max (norm3 (col2 B 0)) (norm3 (col2 B 1)) ≤ M0_max := by omega
    nlinarith
  obtain ⟨hx_bd, hy_bd, _⟩ := coord_bound_of_norm hu1_M0
  have hx_fit : Fits64 u1.1 := by have := abs_lt.mp hx_bd; exact ⟨by omega, by omega⟩
  have hy_fit : Fits64 u1.2.1 := by have := abs_lt.mp hy_bd; exact ⟨by omega, by omega⟩
  have hout : riscvDimensionOutput p 2 gammaNum gammaDen sEnd = vec2OfVec3 u1 := by
    funext i; fin_cases i
    · exact decode_output_single (by decide) hp2 hp3 sEnd 0 u1.1 hx_fit hmem0
    · exact decode_output_single (by decide) hp2 hp3 sEnd 1 u1.2.1 hy_fit hmem1
  obtain ⟨hu1_lat, _⟩ := hspan.inLat2 (inLat2_col0 B) (inLat2_col1 B)
  refine ⟨rfl, ?_, hcyc_ok⟩
  rw [hout]
  refine ⟨vec2_ne_zero_of_norm3_pos hu1_lat.1 hu1_pos, inLattice2_of_inLat2 hu1_lat, ?_⟩
  apply hermiteLengthBound_k2
  rw [squaredNorm_vec2OfVec3 hu1_lat.1]
  have h2d := hermite2d_bound hu1_pos hu12 hg12
  rw [hspan.gram2_eq, gram2_eq_det2_sq] at h2d
  exact h2d

/-! ## Case `k = 3` (`p = 3`, `≤ 35206` cycles!) -/

theorem run_k3 (B : Basis 3) (hB : RiscvDimensionInput 3 B) :
    let result := execute image cycleBoundVal
      (riscvDimensionInitial 3 image B spaceBoundVal gammaNum gammaDen)
      (some (dimensionRegions 3 3 image spaceBoundVal gammaNum gammaDen))
    result.exit = .success ∧
    HermiteShortVector gammaNum gammaDen B (riscvDimensionOutput 3 3 gammaNum gammaDen result.state) ∧
    result.cycles ≤ cycleBoundVal := by
  dsimp only
  set regions := dimensionRegions 3 3 image spaceBoundVal gammaNum gammaDen
  set s0 := riscvDimensionInitial 3 image B spaceBoundVal gammaNum gammaDen
  -- Entry dispatch `0..4 -> 5`
  have hok0 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 0 (by decide)
  obtain ⟨s1, r0, p1, h1_18, h1_r, h1_m⟩ := lift_ld_step (regions := regions) (s := s0) (idx := 0)
    (by decide) (by decide) (init_pc B) rfl (by rw [init_a0]; exact in_addr_add 1 (by decide)) hok0.1 hok0.2
  obtain ⟨s2, r1, p2, h2_5, h2_r, h2_m⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s1) (idx := 1) (by decide) p1 rfl (getReg_x0_eq s1))
  have r2 := step_beq_false (regions := regions) (s := s2) (idx := 2) (by decide) p2 rfl
    (by rw [h2_r .x12 (by decide), h1_r .x12 (by decide), init_a2, h2_5]; decide)
  set s3 := s2.setPC (pcAt 3)
  obtain ⟨s4, r3, p4, h4_5, h4_r, h4_m⟩ := lift_reg_step (by decide)
    (step_addi (regions := regions) (s := s3) (idx := 3) (by decide) rfl rfl (getReg_x0_eq s3))
  have r4 := step_beq_false (regions := regions) (s := s4) (idx := 4) (by decide) p4 rfl
    (by rw [h4_r .x12 (by decide)]; simp only [s3, MachineState.getReg_setPC]
        rw [h2_r .x12 (by decide), h1_r .x12 (by decide), init_a2, h4_5]; decide)
  set s5 := s4.setPC (pcAt 5)
  have hs5_reg (r : Reg) (hr : r ≠ .x18 ∧ r ≠ .x5) : s5.getReg r = s0.getReg r := by
    simp only [s5, MachineState.getReg_setPC]
    rw [h4_r r hr.2]; simp only [s3, MachineState.getReg_setPC]; rw [h2_r r hr.2, h1_r r hr.1]
  have hs5_mem (a : Word) : s5.getMem a = s0.getMem a := by
    simp only [s5, MachineState.getMem_setPC]; rw [h4_m]; simp only [s3, MachineState.getMem_setPC]; rw [h2_m, h1_m]
  have hs5_18 : s5.getReg .x18 = W64 (col3 B 0).1 := by
    simp only [s5, MachineState.getReg_setPC]
    rw [h4_r .x18 (by decide)]; simp only [s3, MachineState.getReg_setPC]
    rw [h2_r .x18 (by decide), h1_18]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 0 0
  -- Load remaining 8 entries (`indices 5..12`)
  have hok1 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 1 (by decide)
  have hok2 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 2 (by decide)
  have hok3 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 3 (by decide)
  have hok4 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 4 (by decide)
  have hok5 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 5 (by decide)
  have hok6 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 6 (by decide)
  have hok7 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 7 (by decide)
  have hok8 := input_load_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 8 (by decide)
  obtain ⟨l1, rl1, pl1, hl1, hl1r, hl1m⟩ := lift_ld_step (regions := regions) (s := s5) (idx := 5)
    (by decide) (by decide) rfl rfl (by rw [hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 2 (by decide)) hok1.1 hok1.2
  obtain ⟨l2, rl2, pl2, hl2, hl2r, hl2m⟩ := lift_ld_step (regions := regions) (s := l1) (idx := 6)
    (by decide) (by decide) pl1 rfl (by rw [hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 3 (by decide)) hok2.1 hok2.2
  obtain ⟨l3, rl3, pl3, hl3, hl3r, hl3m⟩ := lift_ld_step (regions := regions) (s := l2) (idx := 7)
    (by decide) (by decide) pl2 rfl (by rw [hl2r .x10 (by decide), hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 4 (by decide)) hok3.1 hok3.2
  obtain ⟨l4, rl4, pl4, hl4, hl4r, hl4m⟩ := lift_ld_step (regions := regions) (s := l3) (idx := 8)
    (by decide) (by decide) pl3 rfl (by rw [hl3r .x10 (by decide), hl2r .x10 (by decide), hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 5 (by decide)) hok4.1 hok4.2
  obtain ⟨l5, rl5, pl5, hl5, hl5r, hl5m⟩ := lift_ld_step (regions := regions) (s := l4) (idx := 9)
    (by decide) (by decide) pl4 rfl (by rw [hl4r .x10 (by decide), hl3r .x10 (by decide), hl2r .x10 (by decide), hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 6 (by decide)) hok5.1 hok5.2
  obtain ⟨l6, rl6, pl6, hl6, hl6r, hl6m⟩ := lift_ld_step (regions := regions) (s := l5) (idx := 10)
    (by decide) (by decide) pl5 rfl (by rw [hl5r .x10 (by decide), hl4r .x10 (by decide), hl3r .x10 (by decide), hl2r .x10 (by decide), hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 7 (by decide)) hok6.1 hok6.2
  obtain ⟨l7, rl7, pl7, hl7, hl7r, hl7m⟩ := lift_ld_step (regions := regions) (s := l6) (idx := 11)
    (by decide) (by decide) pl6 rfl (by rw [hl6r .x10 (by decide), hl5r .x10 (by decide), hl4r .x10 (by decide), hl3r .x10 (by decide), hl2r .x10 (by decide), hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 8 (by decide)) hok7.1 hok7.2
  obtain ⟨l8, rl8, pl8, hl8, hl8r, hl8m⟩ := lift_ld_step (regions := regions) (s := l7) (idx := 12)
    (by decide) (by decide) pl7 rfl (by rw [hl7r .x10 (by decide), hl6r .x10 (by decide), hl5r .x10 (by decide), hl4r .x10 (by decide), hl3r .x10 (by decide), hl2r .x10 (by decide), hl1r .x10 (by decide), hs5_reg .x10 (by decide), init_a0]; exact in_addr_add 9 (by decide)) hok8.1 hok8.2
  have hl8_mem (a : Word) : l8.getMem a = s0.getMem a := by
    rw [hl8m, hl7m, hl6m, hl5m, hl4m, hl3m, hl2m, hl1m, hs5_mem]
  have hl8_a1 : l8.getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase 3 3) := by
    rw [hl8r .x11 (by decide), hl7r .x11 (by decide), hl6r .x11 (by decide), hl5r .x11 (by decide),
        hl4r .x11 (by decide), hl3r .x11 (by decide), hl2r .x11 (by decide), hl1r .x11 (by decide),
        hs5_reg .x11 (by decide), init_a1]
  have hv1x : l8.getReg .x18 = W64 (col3 B 0).1 := by
    rw [hl8r .x18 (by decide), hl7r .x18 (by decide), hl6r .x18 (by decide), hl5r .x18 (by decide),
        hl4r .x18 (by decide), hl3r .x18 (by decide), hl2r .x18 (by decide), hl1r .x18 (by decide), hs5_18]
  have hv1y : l8.getReg .x19 = W64 (col3 B 0).2.1 := by
    rw [hl8r .x19 (by decide), hl7r .x19 (by decide), hl6r .x19 (by decide), hl5r .x19 (by decide),
        hl4r .x19 (by decide), hl3, hl2m, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 1 0
  have hv1z : l8.getReg .x20 = W64 (col3 B 0).2.2 := by
    rw [hl8r .x20 (by decide), hl7r .x20 (by decide), hl6, hl5m, hl4m, hl3m, hl2m, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 2 0
  have hv2x : l8.getReg .x21 = W64 (col3 B 1).1 := by
    rw [hl8r .x21 (by decide), hl7r .x21 (by decide), hl6r .x21 (by decide), hl5r .x21 (by decide),
        hl4r .x21 (by decide), hl3r .x21 (by decide), hl2r .x21 (by decide), hl1, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 0 1
  have hv2y : l8.getReg .x22 = W64 (col3 B 1).2.1 := by
    rw [hl8r .x22 (by decide), hl7r .x22 (by decide), hl6r .x22 (by decide), hl5r .x22 (by decide),
        hl4, hl3m, hl2m, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 1 1
  have hv2z : l8.getReg .x23 = W64 (col3 B 1).2.2 := by
    rw [hl8r .x23 (by decide), hl7, hl6m, hl5m, hl4m, hl3m, hl2m, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 2 1
  have hv3x : l8.getReg .x24 = W64 (col3 B 2).1 := by
    rw [hl8r .x24 (by decide), hl7r .x24 (by decide), hl6r .x24 (by decide), hl5r .x24 (by decide),
        hl4r .x24 (by decide), hl3r .x24 (by decide), hl2, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 0 2
  have hv3y : l8.getReg .x25 = W64 (col3 B 2).2.1 := by
    rw [hl8r .x25 (by decide), hl7r .x25 (by decide), hl6r .x25 (by decide), hl5, hl4m, hl3m, hl2m, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 1 2
  have hv3z : l8.getReg .x26 = W64 (col3 B 2).2.2 := by
    rw [hl8, hl7m, hl6m, hl5m, hl4m, hl3m, hl2m, hl1m, hs5_mem]
    simpa [col3] using initial_entry_mem (p := 3) (k := 3) (by decide) le_rfl le_rfl B 2 2
  -- Compute initial norms `n1, n2, n3` (`indices 13..27`, 15 steps, 24 cycles)
  obtain ⟨m1, rm1, pm1, hm1_n1, hm1_r, hm1_m⟩ :=
    exec_dot3 (regions := regions) (s := l8) (idx := 13) (by decide) pl8
      rfl rfl rfl rfl rfl (by decide) (by decide) hv1x hv1y hv1z hv1x hv1y hv1z
  obtain ⟨m2, rm2, pm2, hm2_n2, hm2_r, hm2_m⟩ :=
    exec_dot3 (regions := regions) (s := m1) (idx := 18) (by decide) pm1
      rfl rfl rfl rfl rfl (by decide) (by decide)
      ((hm1_r .x21 (by decide) (by decide) (by decide)).trans hv2x)
      ((hm1_r .x22 (by decide) (by decide) (by decide)).trans hv2y)
      ((hm1_r .x23 (by decide) (by decide) (by decide)).trans hv2z)
      ((hm1_r .x21 (by decide) (by decide) (by decide)).trans hv2x)
      ((hm1_r .x22 (by decide) (by decide) (by decide)).trans hv2y)
      ((hm1_r .x23 (by decide) (by decide) (by decide)).trans hv2z)
  obtain ⟨m3, rm3, pm3, hm3_n3, hm3_r, hm3_m⟩ :=
    exec_dot3 (regions := regions) (s := m2) (idx := 23) (by decide) pm2
      rfl rfl rfl rfl rfl (by decide) (by decide)
      ((hm2_r .x24 (by decide) (by decide) (by decide)).trans ((hm1_r .x24 (by decide) (by decide) (by decide)).trans hv3x))
      ((hm2_r .x25 (by decide) (by decide) (by decide)).trans ((hm1_r .x25 (by decide) (by decide) (by decide)).trans hv3y))
      ((hm2_r .x26 (by decide) (by decide) (by decide)).trans ((hm1_r .x26 (by decide) (by decide) (by decide)).trans hv3z))
      ((hm2_r .x24 (by decide) (by decide) (by decide)).trans ((hm1_r .x24 (by decide) (by decide) (by decide)).trans hv3x))
      ((hm2_r .x25 (by decide) (by decide) (by decide)).trans ((hm1_r .x25 (by decide) (by decide) (by decide)).trans hv3y))
      ((hm2_r .x26 (by decide) (by decide) (by decide)).trans ((hm1_r .x26 (by decide) (by decide) (by decide)).trans hv3z))
  have hm3_other (r : Reg) (hr : r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x27 ∧ r ≠ .x30 ∧ r ≠ .x31) :
      m3.getReg r = l8.getReg r := by
    rw [hm3_r r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2,
        hm2_r r hr.2.1 hr.2.2.2.1 hr.2.2.2.2,
        hm1_r r hr.1 hr.2.2.2.1 hr.2.2.2.2]
  have hf_start : BasisFrame m3 (pcAt 28) (BitVec.ofNat 64 (riscvDimensionOutputBase 3 3))
      (col3 B 0) (col3 B 1) (col3 B 2)
      (norm3 (col3 B 0)) (norm3 (col3 B 1)) (norm3 (col3 B 2)) s0.getMem :=
    ⟨pm3,
     (hm3_other .x11 (by decide)).trans hl8_a1,
     (hm3_other .x18 (by decide)).trans hv1x,
     (hm3_other .x19 (by decide)).trans hv1y,
     (hm3_other .x20 (by decide)).trans hv1z,
     (hm3_other .x21 (by decide)).trans hv2x,
     (hm3_other .x22 (by decide)).trans hv2y,
     (hm3_other .x23 (by decide)).trans hv2z,
     (hm3_other .x24 (by decide)).trans hv3x,
     (hm3_other .x25 (by decide)).trans hv3y,
     (hm3_other .x26 (by decide)).trans hv3z,
     (hm3_r .x8 (by decide) (by decide) (by decide)).trans ((hm2_r .x8 (by decide) (by decide) (by decide)).trans hm1_n1),
     (hm3_r .x9 (by decide) (by decide) (by decide)).trans hm2_n2,
     hm3_n3,
     fun a => by rw [hm3_m, hm2_m, hm1_m, hl8_mem]⟩
  have hstartup : GuardedRuns regions s0 m3 28 37 :=
    r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4
      |>.thenDo rl1 |>.thenDo rl2 |>.thenDo rl3 |>.thenDo rl4
      |>.thenDo rl5 |>.thenDo rl6 |>.thenDo rl7 |>.thenDo rl8
      |>.thenDo rm1 |>.thenDo rm2 |>.thenDo rm3
  -- Outer 3D greedy loop (`index 28 -> index 133`, `≤ 35163` cycles!)
  have hdet0 : det3 (col3 B 0) (col3 B 1) (col3 B 2) ^ 2 = B.det ^ 2 := by rw [det_fin3_eq_det3]
  obtain ⟨sLoop, u1, u2, w, st_L, cyc_L, hr_L, hfL, hu1_lat, hu1_pos, hu1_M0, hu1_cube, hst_L, hcyc_L⟩ :=
    outer_loop_spec (regions := regions) hf_start (inLat3_col0 B) (inLat3_col1 B) (inLat3_col2 B)
      hdet0 hB.1 (norm3_col3_le_M0 rfl hB 0) (norm3_col3_le_M0 rfl hB 1) (norm3_col3_le_M0 rfl hB 2)
  -- Store 3 words + HALT (`indices 133..138`, 6 cycles!)
  have hok_o2 := output_store_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 2 (by decide)
  have hok_o1 := output_store_ok (p := 3) (k := 3) (by decide) le_rfl le_rfl 1 (by decide)
  have haddr_o2 : sLoop.getReg .x11 + signExtend12 (16 : BitVec 12) =
      BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8 * 2) := by
    rw [hfL.a1_eq]; exact out_addr_add (by decide) le_rfl le_rfl 2 (by decide)
  have r_sd2 := step_sd (regions := regions) (s := sLoop) (idx := 133) (by decide) hfL.pc_eq rfl
    haddr_o2 hok_o2.1 hok_o2.2
  set sSt2 := (sLoop.setMem (BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8 * 2)) (sLoop.getReg .x20)).setPC (pcAt 134)
  have haddr_o1 : sSt2.getReg .x11 + signExtend12 (8 : BitVec 12) =
      BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8 * 1) := by
    simp only [sSt2, MachineState.getReg_setPC, getReg_setMem_eq, hfL.a1_eq]
    exact out_addr_add (by decide) le_rfl le_rfl 1 (by decide)
  have r_sd1 := step_sd (regions := regions) (s := sSt2) (idx := 134) (by decide) rfl rfl
    haddr_o1 hok_o1.1 hok_o1.2
  set sSt1 := (sSt2.setMem (BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8 * 1)) (sSt2.getReg .x19)).setPC (pcAt 135)
  obtain ⟨sEnd, rTail, pEnd, ht0, ha0, hmem0, hmem_other⟩ :=
    exec_store1_ready (p := 3) (k := 3) (by decide) le_rfl le_rfl (s := sSt1) (x0 := u1.1)
      rfl (by simp [sSt1, sSt2, hfL.a1_eq]) (by simp [sSt1, sSt2, hfL.v1x])
  have hmem1 : sEnd.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8 * 1)) = W64 u1.2.1 := by
    rw [hmem_other _ (out_addr_ne (by decide) le_rfl le_rfl (i := 1) (j := 0) (by decide) (by decide) (by decide))]
    simp [sSt1, sSt2, hfL.v1y]
  have hmem2 : sEnd.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase 3 3 + 8 * 2)) = W64 u1.2.2 := by
    rw [hmem_other _ (out_addr_ne (by decide) le_rfl le_rfl (i := 2) (j := 0) (by decide) (by decide) (by decide))]
    simp only [sSt1, MachineState.getMem_setPC]
    rw [MachineState.getMem_setMem_ne (out_addr_ne (by decide) le_rfl le_rfl (i := 2) (j := 1) (by decide) (by decide) (by decide))]
    simp [sSt2, hfL.v1z]
  have hfull : GuardedRuns regions s0 sEnd (28 + st_L + 1 + 1 + 3) (37 + cyc_L + 1 + 1 + 3) :=
    hstartup.thenDo hr_L |>.thenDo r_sd2 |>.thenDo r_sd1 |>.thenDo rTail
  have hcyc_ok : (37 + cyc_L + 1 + 1 + 3) + 1 ≤ cycleBoundVal := by unfold cycleBoundVal; omega
  have hexec := halt_from_138 hfull pEnd ht0 ha0 (by omega) hcyc_ok
  rw [hexec]
  obtain ⟨hx_bd, hy_bd, hz_bd⟩ := coord_bound_of_norm hu1_M0
  have hx_fit : Fits64 u1.1 := by have := abs_lt.mp hx_bd; exact ⟨by omega, by omega⟩
  have hy_fit : Fits64 u1.2.1 := by have := abs_lt.mp hy_bd; exact ⟨by omega, by omega⟩
  have hz_fit : Fits64 u1.2.2 := by have := abs_lt.mp hz_bd; exact ⟨by omega, by omega⟩
  have hout : riscvDimensionOutput 3 3 gammaNum gammaDen sEnd = vec3OfVec3 u1 := by
    funext i; fin_cases i
    · exact decode_output_single (by decide) le_rfl le_rfl sEnd 0 u1.1 hx_fit hmem0
    · exact decode_output_single (by decide) le_rfl le_rfl sEnd 1 u1.2.1 hy_fit hmem1
    · exact decode_output_single (by decide) le_rfl le_rfl sEnd 2 u1.2.2 hz_fit hmem2
  refine ⟨rfl, ?_, hcyc_ok⟩
  rw [hout]
  refine ⟨vec3_ne_zero_of_norm3_pos hu1_pos, inLattice3_of_inLat3 hu1_lat, ?_⟩
  apply hermiteLengthBound_k3
  rw [squaredNorm_vec3OfVec3]
  exact hu1_cube

end HermiteSVP.Dim3
