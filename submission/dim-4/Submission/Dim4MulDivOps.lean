import Submission.Dim4MulDivBase

/-! `mul256`, `neg256_spec`, `sub256_spec`, `run_neg256_a`, and signed 256-bit negation helpers. -/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

/-- **Complete `mul256` subroutine proof (`idx = 656..706`, 51 steps, 67 cycles).**
Preserves memory and all registers outside `{a0..a3, t0..t6}` (in particular `s0..s11, ra, a4..a7`).
Computes `toU256 a0' a1' a2' a3' = (toU256 a0 a1 a2 a3 * toU256 a4 a5 a6 a7) % B256`! -/
theorem run_mul256 {regions : MemoryRegions} (s : State)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 656)) :
    ∃ s', GuardedRuns regions image s s' 51 67 ∧
      s'.pc = (s.getReg .x1) &&& ~~~(1#64) ∧
      s'.mem = s.mem ∧
      toU256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) =
        (toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13) *
         toU256 (s.getReg .x14) (s.getReg .x15) (s.getReg .x16) (s.getReg .x17)) % B256 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s'.getReg r = s.getReg r) := by
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  -- 4 setup instructions: 656..659
  let s1 := execInstrBr s (.MUL .x5 .x10 .x14)
  let s2 := execInstrBr s1 (.MULHU .x6 .x10 .x14)
  let s3 := execInstrBr s2 (.ADDI .x7 .x0 0)
  let s4 := execInstrBr s3 (.ADDI .x28 .x0 0)
  have p1 := pc_adv s 656 hpc
  have p2 := pc_adv s1 657 p1
  have p3 := pc_adv s2 658 p2
  have p4 := pc_adv s3 659 p3
  have r_init := (((pure_step_exec (regions := regions) (by decide) hpc dec_656).thenDo
    (pure_step_exec (regions := regions) (by decide) p1 dec_657)).thenDo
    (pure_step_exec (regions := regions) (by decide) p2 dec_658)).thenDo
    (pure_step_exec (regions := regions) (by decide) p3 dec_659)
  -- 2 acc1 calls: 660..667, 668..675
  obtain ⟨s5, r_a1, p5, hm5, ht0_5, h6_5, h7_5, h28_5, hrest5⟩ :=
    run_acc1 (regions := regions) (s := s4) (idx := 660) (rx := .x10) (ry := .x15) (by decide) p4
      (by decide) (by decide) dec_660 dec_661 dec_662 dec_663 dec_664 dec_665 dec_666 dec_667
  obtain ⟨s6, r_a2, p6, hm6, ht0_6, h6_6, h7_6, h28_6, hrest6⟩ :=
    run_acc1 (regions := regions) (s := s5) (idx := 668) (rx := .x11) (ry := .x14) (by decide) p5
      (by decide) (by decide) dec_668 dec_669 dec_670 dec_671 dec_672 dec_673 dec_674 dec_675
  -- 3 acc2 calls: 676..681, 682..687, 688..693
  obtain ⟨s7, r_b1, p7, hm7, ht0_7, h6_7, h7_7, h28_7, hrest7⟩ :=
    run_acc2 (regions := regions) (s := s6) (idx := 676) (rx := .x10) (ry := .x16) (by decide) p6
      (by decide) (by decide) dec_676 dec_677 dec_678 dec_679 dec_680 dec_681
  obtain ⟨s8, r_b2, p8, hm8, ht0_8, h6_8, h7_8, h28_8, hrest8⟩ :=
    run_acc2 (regions := regions) (s := s7) (idx := 682) (rx := .x11) (ry := .x15) (by decide) p7
      (by decide) (by decide) dec_682 dec_683 dec_684 dec_685 dec_686 dec_687
  obtain ⟨s9, r_b3, p9, hm9, ht0_9, h6_9, h7_9, h28_9, hrest9⟩ :=
    run_acc2 (regions := regions) (s := s8) (idx := 688) (rx := .x12) (ry := .x14) (by decide) p8
      (by decide) (by decide) dec_688 dec_689 dec_690 dec_691 dec_692 dec_693
  -- 4 acc3 calls: 694..695, 696..697, 698..699, 700..701
  obtain ⟨s10, r_c1, p10, hm10, h28_10, hrest10⟩ :=
    run_acc3 (regions := regions) (s := s9) (idx := 694) (rx := .x10) (ry := .x17) (by decide) p9
      dec_694 dec_695 (by decide) (by decide)
  obtain ⟨s11, r_c2, p11, hm11, h28_11, hrest11⟩ :=
    run_acc3 (regions := regions) (s := s10) (idx := 696) (rx := .x11) (ry := .x16) (by decide) p10
      dec_696 dec_697 (by decide) (by decide)
  obtain ⟨s12, r_c3, p12, hm12, h28_12, hrest12⟩ :=
    run_acc3 (regions := regions) (s := s11) (idx := 698) (rx := .x12) (ry := .x15) (by decide) p11
      dec_698 dec_699 (by decide) (by decide)
  obtain ⟨s13, r_c4, p13, hm13, h28_13, hrest13⟩ :=
    run_acc3 (regions := regions) (s := s12) (idx := 700) (rx := .x13) (ry := .x14) (by decide) p12
      dec_700 dec_701 (by decide) (by decide)
  -- 4 moves + ret: 702..706
  let s14 := execInstrBr s13 (.ADDI .x10 .x5 0)
  let s15 := execInstrBr s14 (.ADDI .x11 .x6 0)
  let s16 := execInstrBr s15 (.ADDI .x12 .x7 0)
  let s17 := execInstrBr s16 (.ADDI .x13 .x28 0)
  let s18 := execInstrBr s17 (.JALR .x0 .x1 0)
  have p14 := pc_adv s13 702 p13
  have p15 := pc_adv s14 703 p14
  have p16 := pc_adv s15 704 p15
  have p17 := pc_adv s16 705 p16
  have r_end := ((((pure_step_exec (regions := regions) (by decide) p13 dec_702).thenDo
    (pure_step_exec (regions := regions) (by decide) p14 dec_703)).thenDo
    (pure_step_exec (regions := regions) (by decide) p15 dec_704)).thenDo
    (pure_step_exec (regions := regions) (by decide) p16 dec_705)).thenDo
    (pure_step_exec (regions := regions) (by decide) p17 dec_706)
  have hall := r_init.thenDo r_a1 |>.thenDo r_a2 |>.thenDo r_b1 |>.thenDo r_b2 |>.thenDo r_b3
    |>.thenDo r_c1 |>.thenDo r_c2 |>.thenDo r_c3 |>.thenDo r_c4 |>.thenDo r_end
  -- Show preserved input registers across s4..s13
  have hkeep : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
      s13.getReg r = s.getReg r := by
    intro r h5 h6 h7 h28 h29 h30 h31
    rw [hrest13 r h28 h29, hrest12 r h28 h29, hrest11 r h28 h29, hrest10 r h28 h29,
        hrest9 r h7 h28 h29 h30 h31, hrest8 r h7 h28 h29 h30 h31, hrest7 r h7 h28 h29 h30 h31,
        hrest6 r h6 h7 h28 h29 h30 h31, hrest5 r h6 h7 h28 h29 h30 h31]
    simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h5, h6, h7, h28]
  refine ⟨s18, by simpa only [instructionCycles, Nat.reduceAdd] using hall, ?_, ?_, ?_, ?_⟩
  · -- pc = ra &&& ~~~1
    have hra : s17.getReg .x1 = s.getReg .x1 := by
      simp [s17, s16, s15, s14, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      exact hkeep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    change (s17.getReg .x1 + signExtend12 0) &&& ~~~1#64 = _
    rw [hra]; simp [signExtend12]
  · -- mem unchanged
    simp [s18, s17, s16, s15, s14, execInstrBr, MachineState.setReg, MachineState.setPC,
          hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, s4, s3, s2, s1]
  · -- Exact 256-bit low product identity modulo `B256 = B64^4`!
    set a0 := s.getReg .x10; set a1 := s.getReg .x11; set a2 := s.getReg .x12; set a3 := s.getReg .x13
    set b0 := s.getReg .x14; set b1 := s.getReg .x15; set b2 := s.getReg .x16; set b3 := s.getReg .x17
    have hg4 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → s4.getReg r = s.getReg r := by
      intro r h5 h6 h7 h28
      simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h5, h6, h7, h28]
    have hg5 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s5.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest5 r h6 h7 h28 h29 h30 h31).trans (hg4 r h5 h6 h7 h28)
    have hg6 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s6.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest6 r h6 h7 h28 h29 h30 h31).trans (hg5 r h5 h6 h7 h28 h29 h30 h31)
    have hg7 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s7.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest7 r h7 h28 h29 h30 h31).trans (hg6 r h5 h6 h7 h28 h29 h30 h31)
    have hg8 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s8.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest8 r h7 h28 h29 h30 h31).trans (hg7 r h5 h6 h7 h28 h29 h30 h31)
    have hg9 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s9.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest9 r h7 h28 h29 h30 h31).trans (hg8 r h5 h6 h7 h28 h29 h30 h31)
    have hg10 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s10.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest10 r h28 h29).trans (hg9 r h5 h6 h7 h28 h29 h30 h31)
    have hg11 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s11.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest11 r h28 h29).trans (hg10 r h5 h6 h7 h28 h29 h30 h31)
    have hg12 : ∀ r : Reg, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s12.getReg r = s.getReg r := fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrest12 r h28 h29).trans (hg11 r h5 h6 h7 h28 h29 h30 h31)
    have ht0_eq : s13.getReg .x5 = a0 * b0 := by
      rw [hrest13 .x5 (by decide) (by decide), hrest12 .x5 (by decide) (by decide),
          hrest11 .x5 (by decide) (by decide), hrest10 .x5 (by decide) (by decide),
          ht0_9, ht0_8, ht0_7, ht0_6, ht0_5]
      simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, a0, b0]
    have h6_eq : s13.getReg .x6 = s6.getReg .x6 := by
      rw [hrest13 .x6 (by decide) (by decide), hrest12 .x6 (by decide) (by decide),
          hrest11 .x6 (by decide) (by decide), hrest10 .x6 (by decide) (by decide),
          h6_9, h6_8, h6_7]
    have h7_eq : s13.getReg .x7 = s9.getReg .x7 := by
      rw [hrest13 .x7 (by decide) (by decide), hrest12 .x7 (by decide) (by decide),
          hrest11 .x7 (by decide) (by decide), hrest10 .x7 (by decide) (by decide)]
    have ho : s18.getReg .x10 = s13.getReg .x5 ∧ s18.getReg .x11 = s13.getReg .x6 ∧
              s18.getReg .x12 = s13.getReg .x7 ∧ s18.getReg .x13 = s13.getReg .x28 := by
      simp [s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg, MachineState.setReg,
        MachineState.setPC, show signExtend12 0#12 = 0#64 by decide]
    rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, ht0_eq, h6_eq, h7_eq]
    have hstep0 : (s4.getReg .x5).toNat + B64 * ((s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat + B64 ^ 2 * (s4.getReg .x28).toNat) =
        a0.toNat * b0.toNat := by
      have hm0 := mul_mulhu_eq a0 b0
      simp only [s4, s3, s2, s1, execInstrBr, MachineState.getReg_setReg_eq, MachineState.getReg_setReg_ne,
        ne_eq, reduceCtorEq, not_false_eq_true, BitVec.add_zero, show (0 : Word).toNat = 0 from rfl,
        mul_zero, add_zero, a0, b0, MachineState.getReg_setPC,
        show s.getReg .x0 = 0#64 from rfl, show signExtend12 0 = 0#64 by decide]
      change (a0 * b0).toNat + B64 * (rv64_mulhu a0 b0).toNat = a0.toNat * b0.toNat
      exact hm0
    have ha1 := acc1_mod (s4.getReg .x6) (s4.getReg .x7) (s4.getReg .x28) a0 b1
    have ha2 := acc1_mod (s5.getReg .x6) (s5.getReg .x7) (s5.getReg .x28) a1 b0
    have hb1 := acc2_mod (s6.getReg .x7) (s6.getReg .x28) a0 b2
    have hb2 := acc2_mod (s7.getReg .x7) (s7.getReg .x28) a1 b1
    have hb3 := acc2_mod (s8.getReg .x7) (s8.getReg .x28) a2 b0
    -- Rewrite s5..s13 limb registers cleanly
    have hS5 : ((s5.getReg .x6).toNat + B64 * (s5.getReg .x7).toNat + B64 ^ 2 * (s5.getReg .x28).toNat) % B64 ^ 3 =
        ((s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat + B64 ^ 2 * (s4.getReg .x28).toNat + a0.toNat * b1.toNat) % B64 ^ 3 := by
      rw [h6_5, h7_5, h28_5, hg4 .x10 (by decide) (by decide) (by decide) (by decide),
          hg4 .x15 (by decide) (by decide) (by decide) (by decide)] at *; exact ha1
    have hS6 : ((s6.getReg .x6).toNat + B64 * (s6.getReg .x7).toNat + B64 ^ 2 * (s6.getReg .x28).toNat) % B64 ^ 3 =
        ((s5.getReg .x6).toNat + B64 * (s5.getReg .x7).toNat + B64 ^ 2 * (s5.getReg .x28).toNat + a1.toNat * b0.toNat) % B64 ^ 3 := by
      rw [h6_6, h7_6, h28_6, hg5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg5 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at *; exact ha2
    have hS7 : ((s7.getReg .x7).toNat + B64 * (s7.getReg .x28).toNat) % B64 ^ 2 =
        ((s6.getReg .x7).toNat + B64 * (s6.getReg .x28).toNat + a0.toNat * b2.toNat) % B64 ^ 2 := by
      rw [h7_7, h28_7, hg6 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg6 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at *; exact hb1
    have hS8 : ((s8.getReg .x7).toNat + B64 * (s8.getReg .x28).toNat) % B64 ^ 2 =
        ((s7.getReg .x7).toNat + B64 * (s7.getReg .x28).toNat + a1.toNat * b1.toNat) % B64 ^ 2 := by
      rw [h7_8, h28_8, hg7 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg7 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at *; exact hb2
    have hS9 : ((s9.getReg .x7).toNat + B64 * (s9.getReg .x28).toNat) % B64 ^ 2 =
        ((s8.getReg .x7).toNat + B64 * (s8.getReg .x28).toNat + a2.toNat * b0.toNat) % B64 ^ 2 := by
      rw [h7_9, h28_9, hg8 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg8 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at *; exact hb3
    have hS13 : (s13.getReg .x28).toNat % B64 =
        ((s9.getReg .x28).toNat + a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) % B64 := by
      rw [h28_13, h28_12, h28_11, h28_10,
          hg12 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg12 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg11 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg11 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg10 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg10 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg9 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg9 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      rw [show B64 = 2 ^ 64 from rfl]
      simp only [Nat.mod_mod, a0, a1, a2, a3, b0, b1, b2, b3]
    -- Combine via `Nat.ModEq`!
    have hB : B256 = B64 ^ 4 := by unfold B256 B64; ring
    have hB_scale2 : ∀ x y, x % B64 ^ 2 = y % B64 ^ 2 → (B64 ^ 2 * x) % B64 ^ 4 = (B64 ^ 2 * y) % B64 ^ 4 := by
      intro x y h; rw [show B64 ^ 4 = B64 ^ 2 * B64 ^ 2 by ring, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
    have hB_scale3 : ∀ x y, x % B64 = y % B64 → (B64 ^ 3 * x) % B64 ^ 4 = (B64 ^ 3 * y) % B64 ^ 4 := by
      intro x y h; rw [show B64 ^ 4 = B64 ^ 3 * B64 by ring, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
    have hB_scale1 : ∀ x y, x % B64 ^ 3 = y % B64 ^ 3 → (B64 * x) % B64 ^ 4 = (B64 * y) % B64 ^ 4 := by
      intro x y h; rw [show B64 ^ 4 = B64 * B64 ^ 3 by ring, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]
    rw [hB]
    have hU : toU256 (a0 * b0) (s6.getReg .x6) (s9.getReg .x7) (s13.getReg .x28) =
        (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat + B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s13.getReg .x28).toNat) := by
      unfold toU256; ring
    rw [hU]
    have hRHS_eq : toU256 a0 a1 a2 a3 * toU256 b0 b1 b2 b3 ≡
        a0.toNat * b0.toNat + B64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
        B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
        B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) [MOD B64 ^ 4] := by
      unfold toU256
      have hd : B64 ^ 4 ∣ B64 ^ 4 * (a1.toNat * b3.toNat + a2.toNat * b2.toNat + a3.toNat * b1.toNat +
          B64 * (a2.toNat * b3.toNat + a3.toNat * b2.toNat) + B64 ^ 2 * (a3.toNat * b3.toNat)) := dvd_mul_right _ _
      change _ % B64 ^ 4 = _ % B64 ^ 4
      have hring : (a0.toNat + B64 * (a1.toNat + B64 * (a2.toNat + B64 * a3.toNat))) *
          (b0.toNat + B64 * (b1.toNat + B64 * (b2.toNat + B64 * b3.toNat))) =
          (a0.toNat * b0.toNat + B64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
          B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
          B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat)) +
          B64 ^ 4 * (a1.toNat * b3.toNat + a2.toNat * b2.toNat + a3.toNat * b1.toNat +
          B64 * (a2.toNat * b3.toNat + a3.toNat * b2.toNat) + B64 ^ 2 * (a3.toNat * b3.toNat)) := by ring
      rw [hring, Nat.add_mul_mod_self_left]
    have hM1 : (s6.getReg .x6).toNat + B64 * (s6.getReg .x7).toNat + B64 ^ 2 * (s6.getReg .x28).toNat ≡
        (s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat + B64 ^ 2 * (s4.getReg .x28).toNat +
        a0.toNat * b1.toNat + a1.toNat * b0.toNat [MOD B64 ^ 3] := by
      change _ % B64 ^ 3 = _ % B64 ^ 3
      rw [hS6, Nat.add_mod, hS5, ← Nat.add_mod, add_assoc]
    have hM2 : (s9.getReg .x7).toNat + B64 * (s9.getReg .x28).toNat ≡
        (s6.getReg .x7).toNat + B64 * (s6.getReg .x28).toNat +
        a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat [MOD B64 ^ 2] := by
      have e1 : (s9.getReg .x7).toNat + B64 * (s9.getReg .x28).toNat ≡
          (s8.getReg .x7).toNat + B64 * (s8.getReg .x28).toNat + a2.toNat * b0.toNat [MOD B64 ^ 2] := hS9
      have e2 : (s8.getReg .x7).toNat + B64 * (s8.getReg .x28).toNat ≡
          (s7.getReg .x7).toNat + B64 * (s7.getReg .x28).toNat + a1.toNat * b1.toNat [MOD B64 ^ 2] := hS8
      have e3 : (s7.getReg .x7).toNat + B64 * (s7.getReg .x28).toNat ≡
          (s6.getReg .x7).toNat + B64 * (s6.getReg .x28).toNat + a0.toNat * b2.toNat [MOD B64 ^ 2] := hS7
      have := e1.trans ((e2.add_right _).trans ((e3.add_right _).add_right _))
      simpa only [Nat.add_assoc] using this
    have hmod_step : ((a0 * b0).toNat + B64 * (s6.getReg .x6).toNat +
        B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s13.getReg .x28).toNat)) % B64 ^ 4 =
        (a0.toNat * b0.toNat + B64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
        B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
        B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat)) % B64 ^ 4 := by
      have hm1' : B64 * ((s6.getReg .x6).toNat + B64 * (s6.getReg .x7).toNat + B64 ^ 2 * (s6.getReg .x28).toNat) ≡
          B64 * ((s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat + B64 ^ 2 * (s4.getReg .x28).toNat +
            a0.toNat * b1.toNat + a1.toNat * b0.toNat) [MOD B64 ^ 4] := hB_scale1 _ _ hM1
      have hm2' : B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s9.getReg .x28).toNat) ≡
          B64 ^ 2 * ((s6.getReg .x7).toNat + B64 * (s6.getReg .x28).toNat +
            a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) [MOD B64 ^ 4] := hB_scale2 _ _ hM2
      have hm3' : B64 ^ 3 * (s13.getReg .x28).toNat ≡
          B64 ^ 3 * ((s9.getReg .x28).toNat + a0.toNat * b3.toNat + a1.toNat * b2.toNat +
            a2.toNat * b1.toNat + a3.toNat * b0.toNat) [MOD B64 ^ 4] := hB_scale3 _ _ hS13
      have h0eq : (a0 * b0).toNat = (s4.getReg .x5).toNat := by
        simp [s4, s3, s2, s1, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, a0, b0]
      have hfin : (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat +
            B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s13.getReg .x28).toNat) ≡
          a0.toNat * b0.toNat + B64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
            B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) [MOD B64 ^ 4] := by
        have p1 := hm3'.add_left ((a0 * b0).toNat + B64 * (s6.getReg .x6).toNat + B64 ^ 2 * (s9.getReg .x7).toNat)
        have p2 := hm2'.add_left ((a0 * b0).toNat + B64 * (s6.getReg .x6).toNat)
          |>.add_right (B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat))
        have p3 := hm1'.add_left (a0 * b0).toNat
          |>.add_right (B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat))
        have r1 : (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat +
            B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s13.getReg .x28).toNat) =
            (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat + B64 ^ 2 * (s9.getReg .x7).toNat + B64 ^ 3 * (s13.getReg .x28).toNat := by ring
        have r2 : (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat + B64 ^ 2 * (s9.getReg .x7).toNat +
            B64 ^ 3 * ((s9.getReg .x28).toNat + a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) =
            (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat + B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s9.getReg .x28).toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) := by ring
        have r3 : (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat +
            B64 ^ 2 * ((s6.getReg .x7).toNat + B64 * (s6.getReg .x28).toNat + a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) =
            (a0 * b0).toNat + B64 * ((s6.getReg .x6).toNat + B64 * (s6.getReg .x7).toNat + B64 ^ 2 * (s6.getReg .x28).toNat) +
            (B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat)) := by ring
        have r4 : (a0 * b0).toNat + B64 * ((s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat + B64 ^ 2 * (s4.getReg .x28).toNat +
            a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
            (B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat)) =
            a0.toNat * b0.toNat + B64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
            B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
            B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) := by
          rw [h0eq]
          have hstep0_z : ((s4.getReg .x5).toNat : Int) + B64 * ((s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat +
              B64 ^ 2 * (s4.getReg .x28).toNat) = a0.toNat * b0.toNat := by exact_mod_cast hstep0
          have hz : ((s4.getReg .x5).toNat : Int) + B64 * ((s4.getReg .x6).toNat + B64 * (s4.getReg .x7).toNat + B64 ^ 2 * (s4.getReg .x28).toNat +
              a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
              (B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
              B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat)) =
              a0.toNat * b0.toNat + B64 * (a0.toNat * b1.toNat + a1.toNat * b0.toNat) +
              B64 ^ 2 * (a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat) +
              B64 ^ 3 * (a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat) := by
            linear_combination hstep0_z
          exact_mod_cast hz
        rw [r1]; exact p1.trans (by rw [r2]; exact p2.trans (by rw [r3]; exact p3.trans (by rw [r4])))
      exact hfin
    have hlt_out : (a0 * b0).toNat + B64 * (s6.getReg .x6).toNat +
        B64 ^ 2 * ((s9.getReg .x7).toNat + B64 * (s13.getReg .x28).toNat) < B64 ^ 4 := by
      have := toU256_lt (a0 * b0) (s6.getReg .x6) (s9.getReg .x7) (s13.getReg .x28)
      rwa [hU, hB] at this
    rw [← Nat.mod_eq_of_lt hlt_out]
    exact hmod_step.trans hRHS_eq.symm
  · intro r h10 h11 h12 h13 h5 h6 h7 h28 h29 h30 h31
    simp [s18, s17, s16, s15, s14, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC,
      h10, h11, h12, h13]
    exact hkeep r h5 h6 h7 h28 h29 h30 h31

/-- Unsigned 256-bit negation modulo `B256`: `toU256 (neg256 a) = (B256 - toU256 a) % B256`. -/
theorem neg256_spec (a0 a1 a2 a3 : Limb) :
    let m1 : Limb := BitVec.ofInt 64 (-1)
    let x0 := a0 ^^^ m1; let x1 := a1 ^^^ m1; let x2 := a2 ^^^ m1; let x3 := a3 ^^^ m1
    let r0 := x0 + 1#64; let c0 : Limb := if BitVec.ult r0 1#64 then 1#64 else 0#64
    let r1 := x1 + c0; let c1 : Limb := if BitVec.ult r1 c0 then 1#64 else 0#64
    let r2 := x2 + c1; let c2 : Limb := if BitVec.ult r2 c1 then 1#64 else 0#64
    let r3 := x3 + c2
    toU256 r0 r1 r2 r3 = (B256 - toU256 a0 a1 a2 a3) % B256 := by
  intro m1 x0 x1 x2 x3 r0 c0 r1 c1 r2 c2 r3
  have hxor : ∀ a : Limb, (a ^^^ m1).toNat = B64 - 1 - a.toNat := by
    intro a; have ha := a.isLt
    have hnot : (a ^^^ m1) = ~~~a := by
      have hm1 : m1 = BitVec.allOnes 64 := by decide
      rw [hm1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes, hi]
      rw [show (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 by decide,
          BitVec.getElem_allOnes, Bool.xor_true]
    rw [hnot, BitVec.toNat_not]; unfold B64; omega
  have h0 := limb_add_carry x0 1#64
  have h1 := limb_add_carry x1 c0
  have h2 := limb_add_carry x2 c1
  have h3 : r3.toNat = (x3.toNat + c2.toNat) % B64 := BitVec.toNat_add x3 c2
  have hc0 : c0.toNat = if BitVec.ult r0 1#64 then 1 else 0 := by dsimp [c0]; split_ifs <;> decide
  have hc1 : c1.toNat = if BitVec.ult r1 c0 then 1 else 0 := by dsimp [c1]; split_ifs <;> decide
  have hc2 : c2.toNat = if BitVec.ult r2 c1 then 1 else 0 := by dsimp [c2]; split_ifs <;> decide
  have hx0 := hxor a0; have hx1 := hxor a1; have hx2 := hxor a2; have hx3 := hxor a3
  have h1n : (1#64 : Limb).toNat = 1 := rfl
  have hr0 := r0.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt; have hr3 := r3.isLt
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hc0b : c0.toNat ≤ 1 := by rw [hc0]; split_ifs <;> omega
  have hc1b : c1.toNat ≤ 1 := by rw [hc1]; split_ifs <;> omega
  have hc2b : c2.toNat ≤ 1 := by rw [hc2]; split_ifs <;> omega
  have h01 : (r0.toNat + B64 * c0.toNat = x0.toNat + 1) := by rw [← hc0, ← h1n] at h0; exact h0
  have h12 : (r1.toNat + B64 * c1.toNat = x1.toNat + c0.toNat) := by rw [← hc1] at h1; exact h1
  have h23 : (r2.toNat + B64 * c2.toNat = x2.toNat + c1.toNat) := by rw [← hc2] at h2; exact h2
  have hsum : r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * (x3.toNat + c2.toNat) =
      x0.toNat + B64 * x1.toNat + B64 ^ 2 * x2.toNat + B64 ^ 3 * x3.toNat + 1 := by
    linear_combination h01 + B64 * h12 + B64 ^ 2 * h23
  have hBpos : 0 < B64 := by unfold B64; positivity
  have hB256 : B256 = B64 ^ 4 := by unfold B256 B64; norm_num
  have hXsum : x0.toNat + B64 * x1.toNat + B64 ^ 2 * x2.toNat + B64 ^ 3 * x3.toNat + 1 =
      B256 - toU256 a0 a1 a2 a3 := by
    have hlt := toU256_lt a0 a1 a2 a3
    have hsum_all : (x0.toNat + a0.toNat) + B64 * (x1.toNat + a1.toNat) +
        B64 ^ 2 * (x2.toNat + a2.toNat) + B64 ^ 3 * (x3.toNat + a3.toNat) = B256 - 1 := by
      have s0 : x0.toNat + a0.toNat = B64 - 1 := by rw [show x0 = a0 ^^^ m1 from rfl, hx0]; unfold B64 at *; omega
      have s1 : x1.toNat + a1.toNat = B64 - 1 := by rw [show x1 = a1 ^^^ m1 from rfl, hx1]; unfold B64 at *; omega
      have s2 : x2.toNat + a2.toNat = B64 - 1 := by rw [show x2 = a2 ^^^ m1 from rfl, hx2]; unfold B64 at *; omega
      have s3 : x3.toNat + a3.toNat = B64 - 1 := by rw [show x3 = a3 ^^^ m1 from rfl, hx3]; unfold B64 at *; omega
      rw [s0, s1, s2, s3]; unfold B64 B256; norm_num
    have h1 : x0.toNat + B64 * x1.toNat + B64 ^ 2 * x2.toNat + B64 ^ 3 * x3.toNat +
        toU256 a0 a1 a2 a3 = B256 - 1 := by
      unfold toU256; linear_combination hsum_all
    have hBpos' : 0 < B256 := by unfold B256; positivity
    omega
  have hmod3 : (r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * ((x3.toNat + c2.toNat) % B64)) =
      (r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * (x3.toNat + c2.toNat)) % B64 ^ 4 := by
    have hr0 := r0.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt
    have hx3l : x3.toNat < B64 := by unfold B64; omega
    have hlt_low : r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat < B64 ^ 3 := by
      have e0 : r0.toNat ≤ B64 - 1 := by unfold B64; omega
      have e1 : r1.toNat ≤ B64 - 1 := by unfold B64; omega
      have e2 : r2.toNat ≤ B64 - 1 := by unfold B64; omega
      calc r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat
          ≤ (B64 - 1) + B64 * (B64 - 1) + B64 ^ 2 * (B64 - 1) := by
            exact Nat.add_le_add (Nat.add_le_add e0 (Nat.mul_le_mul_left _ e1)) (Nat.mul_le_mul_left _ e2)
        _ < B64 ^ 3 := by unfold B64; norm_num
    have hq : x3.toNat + c2.toNat < 2 * B64 := by omega
    by_cases hov : x3.toNat + c2.toNat < B64
    · rw [Nat.mod_eq_of_lt hov, Nat.mod_eq_of_lt]
      calc r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * (x3.toNat + c2.toNat)
          < B64 ^ 3 + B64 ^ 3 * (x3.toNat + c2.toNat) := Nat.add_lt_add_right hlt_low _
        _ = B64 ^ 3 * (x3.toNat + c2.toNat + 1) := by ring
        _ ≤ B64 ^ 3 * B64 := Nat.mul_le_mul_left _ (by omega)
        _ = B64 ^ 4 := by ring
    · have hsub : (x3.toNat + c2.toNat) % B64 = x3.toNat + c2.toNat - B64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have hhi : r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * (x3.toNat + c2.toNat) =
          B64 ^ 4 + (r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * (x3.toNat + c2.toNat - B64)) := by
        have h1 : B64 ^ 3 * (x3.toNat + c2.toNat) = B64 ^ 4 + B64 ^ 3 * (x3.toNat + c2.toNat - B64) := by
          have hs : x3.toNat + c2.toNat = B64 + (x3.toNat + c2.toNat - B64) := by omega
          conv_lhs => rw [hs]
          rw [mul_add, show B64 ^ 3 * B64 = B64 ^ 4 by ring]
        omega
      rw [hhi, Nat.add_mod_left, Nat.mod_eq_of_lt]
      calc r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * (x3.toNat + c2.toNat - B64)
          < B64 ^ 3 + B64 ^ 3 * (x3.toNat + c2.toNat - B64) := Nat.add_lt_add_right hlt_low _
        _ = B64 ^ 3 * (x3.toNat + c2.toNat - B64 + 1) := by ring
        _ ≤ B64 ^ 3 * B64 := Nat.mul_le_mul_left _ (by omega)
        _ = B64 ^ 4 := by ring
  have hU : toU256 r0 r1 r2 r3 = r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat + B64 ^ 3 * r3.toNat := by
    unfold toU256; ring
  rw [hU, h3, hmod3, hsum, hXsum, hB256]

/-- Unsigned 256-bit in-place subtraction: when `b ≤ a`, `toU256 (a - b) = toU256 a - toU256 b`. -/
theorem sub256_spec (a0 a1 a2 a3 b0 b1 b2 b3 : Limb)
    (hle : toU256 b0 b1 b2 b3 ≤ toU256 a0 a1 a2 a3) :
    let br0 : Limb := if BitVec.ult a0 b0 then 1#64 else 0#64
    let r0 := a0 - b0
    let br1a : Limb := if BitVec.ult a1 b1 then 1#64 else 0#64
    let t1 := a1 - b1
    let br1b : Limb := if BitVec.ult t1 br0 then 1#64 else 0#64
    let r1 := t1 - br0
    let br1 := br1a ||| br1b
    let br2a : Limb := if BitVec.ult a2 b2 then 1#64 else 0#64
    let t2 := a2 - b2
    let br2b : Limb := if BitVec.ult t2 br1 then 1#64 else 0#64
    let r2 := t2 - br1
    let br2 := br2a ||| br2b
    let r3 := a3 - b3 - br2
    toU256 r0 r1 r2 r3 = toU256 a0 a1 a2 a3 - toU256 b0 b1 b2 b3 := by
  intro br0 r0 br1a t1 br1b r1 br1 br2a t2 br2b r2 br2 r3
  have hb0 := (limb_sub_borrow a0 b0).2
  have hb1 := limb_sub_borrow3 a1 b1 br0 (by dsimp [br0]; split_ifs <;> decide)
  have hbr1_eq : br1.toNat = (if BitVec.ult a1 b1 then 1 else 0) + (if BitVec.ult t1 br0 then 1 else 0) := by
    have hle1 := hb1.2
    dsimp [br1, br1a, br1b]
    by_cases h1 : BitVec.ult a1 b1 = true <;> by_cases h2 : BitVec.ult t1 br0 = true
    · simp [t1, h1, h2] at hle1
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_false]; decide
  have hb2 := limb_sub_borrow3 a2 b2 br1 (by rw [hbr1_eq]; exact hb1.2)
  have hbr2_eq : br2.toNat = (if BitVec.ult a2 b2 then 1 else 0) + (if BitVec.ult t2 br1 then 1 else 0) := by
    have hle2 := hb2.2
    dsimp [br2, br2a, br2b]
    by_cases h1 : BitVec.ult a2 b2 = true <;> by_cases h2 : BitVec.ult t2 br1 = true
    · simp [t2, h1, h2] at hle2
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_true, ite_false]; decide
    · simp only [h1, h2, Bool.false_eq_true, ite_false]; decide
  have hb3 := limb_sub_borrow3 a3 b3 br2 (by rw [hbr2_eq]; exact hb2.2)
  have hbr0 : br0.toNat = if BitVec.ult a0 b0 then 1 else 0 := by dsimp [br0]; split_ifs <;> decide
  have hr0 := r0.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt; have hr3 := r3.isLt
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have hb0' := b0.isLt; have hb1' := b1.isLt; have hb2' := b2.isLt; have hb3' := b3.isLt
  have h1e := hb1.1; have h2e := hb2.1; have h3e := hb3.1
  rw [← hbr1_eq] at h1e; rw [← hbr2_eq] at h2e; rw [← hbr0] at hb0
  have hb0_add : r0.toNat + b0.toNat = a0.toNat + B64 * br0.toNat := by
    have hle0 : b0.toNat ≤ a0.toNat + B64 * br0.toNat := by
      rw [hbr0]; unfold B64; simp only [BitVec.ult]
      by_cases h : a0.toNat < b0.toNat <;> simp [h] <;> omega
    change (a0 - b0).toNat + b0.toNat = a0.toNat + B64 * br0.toNat
    omega
  have h3_no : br2.toNat + b3.toNat ≤ a3.toNat := by
    by_contra hgt; push Not at hgt
    have hlow : r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat < B64 ^ 3 := by
      have e0 : r0.toNat ≤ B64 - 1 := by unfold B64 at *; omega
      have e1 : r1.toNat ≤ B64 - 1 := by unfold B64 at *; omega
      have e2 : r2.toNat ≤ B64 - 1 := by unfold B64 at *; omega
      calc r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat
          ≤ (B64 - 1) + B64 * (B64 - 1) + B64 ^ 2 * (B64 - 1) :=
            Nat.add_le_add (Nat.add_le_add e0 (Nat.mul_le_mul_left _ e1)) (Nat.mul_le_mul_left _ e2)
        _ < B64 ^ 3 := by unfold B64; norm_num
    have hsum_eq : (r0.toNat + B64 * r1.toNat + B64 ^ 2 * r2.toNat) + toU256 b0 b1 b2 b3 +
        B64 ^ 3 * a3.toNat = toU256 a0 a1 a2 a3 + B64 ^ 3 * (br2.toNat + b3.toNat) := by
      have hz : ((r0.toNat : Int) + B64 * r1.toNat + B64 ^ 2 * r2.toNat) +
          (b0.toNat + B64 * (b1.toNat + B64 * (b2.toNat + B64 * b3.toNat))) + B64 ^ 3 * a3.toNat =
          (a0.toNat + B64 * (a1.toNat + B64 * (a2.toNat + B64 * a3.toNat))) + B64 ^ 3 * (br2.toNat + b3.toNat) := by
        zify at hb0_add h1e h2e
        change (r0.toNat : Int) + b0.toNat = a0.toNat + B64 * br0.toNat at hb0_add
        change (r1.toNat : Int) + b1.toNat + br0.toNat = a1.toNat + B64 * br1.toNat at h1e
        change (r2.toNat : Int) + b2.toNat + br1.toNat = a2.toNat + B64 * br2.toNat at h2e
        linear_combination hb0_add + (B64 : Int) * h1e + (B64 : Int) ^ 2 * h2e
      unfold toU256; exact_mod_cast hz
    have hstep : B64 ^ 3 * (a3.toNat + 1) ≤ B64 ^ 3 * (br2.toNat + b3.toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul_s : B64 ^ 3 * (a3.toNat + 1) = B64 ^ 3 * a3.toNat + B64 ^ 3 := by ring
    linarith only [hle, hsum_eq, hstep, hlow, hmul_s]
  have h3_exact : r3.toNat + b3.toNat + br2.toNat = a3.toNat := by
    have hbr3_le := hb3.2
    have hbr3_0 : (if BitVec.ult a3 b3 then 1 else 0) + (if BitVec.ult (a3 - b3) br2 then 1 else 0) = 0 := by
      have h1 : ¬BitVec.ult a3 b3 := by simp [BitVec.ult]; omega
      have h2 : ¬BitVec.ult (a3 - b3) br2 := by
        simp [BitVec.ult, BitVec.toNat_sub]; omega
      simp [h1, h2]
    rw [hbr3_0, mul_zero, add_zero] at h3e
    exact h3e
  have hmain : toU256 r0 r1 r2 r3 + toU256 b0 b1 b2 b3 = toU256 a0 a1 a2 a3 := by
    have hz : ((r0.toNat : Int) + B64 * (r1.toNat + B64 * (r2.toNat + B64 * r3.toNat))) +
        (b0.toNat + B64 * (b1.toNat + B64 * (b2.toNat + B64 * b3.toNat))) =
        a0.toNat + B64 * (a1.toNat + B64 * (a2.toNat + B64 * a3.toNat)) := by
      zify at hb0_add h1e h2e h3_exact
      change (r0.toNat : Int) + b0.toNat = a0.toNat + B64 * br0.toNat at hb0_add
      change (r1.toNat : Int) + b1.toNat + br0.toNat = a1.toNat + B64 * br1.toNat at h1e
      change (r2.toNat : Int) + b2.toNat + br1.toNat = a2.toNat + B64 * br2.toNat at h2e
      linear_combination hb0_add + (B64 : Int) * h1e + (B64 : Int) ^ 2 * h2e + (B64 : Int) ^ 3 * h3_exact
    unfold toU256; exact_mod_cast hz
  omega

/-- Generic `neg256_inplace` block on `a0..a3` (`12` instructions, `t0` and `t1` temps,
zero memory accesses). -/
theorem run_neg256_a {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx + 12 < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (d0 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (4095 : BitVec 12))))
    (d1 : (image.code[idx+1]?).bind decodeInstruction = some (.base (.XOR .x10 .x10 .x5)))
    (d2 : (image.code[idx+2]?).bind decodeInstruction = some (.base (.XOR .x11 .x11 .x5)))
    (d3 : (image.code[idx+3]?).bind decodeInstruction = some (.base (.XOR .x12 .x12 .x5)))
    (d4 : (image.code[idx+4]?).bind decodeInstruction = some (.base (.XOR .x13 .x13 .x5)))
    (d5 : (image.code[idx+5]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (1 : BitVec 12))))
    (d6 : (image.code[idx+6]?).bind decodeInstruction = some (.base (.SLTIU .x6 .x10 (1 : BitVec 12))))
    (d7 : (image.code[idx+7]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)))
    (d8 : (image.code[idx+8]?).bind decodeInstruction = some (.base (.SLTU .x6 .x11 .x6)))
    (d9 : (image.code[idx+9]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x6)))
    (d10 : (image.code[idx+10]?).bind decodeInstruction = some (.base (.SLTU .x6 .x12 .x6)))
    (d11 : (image.code[idx+11]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x6))) :
    ∃ s', GuardedRuns regions image s s' 12 12 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 12)) ∧
      s'.mem = s.mem ∧
      toU256 (s'.getReg .x10) (s'.getReg .x11) (s'.getReg .x12) (s'.getReg .x13) =
        (B256 - toU256 (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)) % B256 ∧
      (∀ r : Reg, r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x5 → r ≠ .x6 →
        s'.getReg r = s.getReg r) := by
  have pc_adv : ∀ (st : State) (k : Nat), st.pc = BitVec.ofNat 64 (4096 + 4 * k) →
      st.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (k + 1)) := by
    intro st k h; rw [h]; change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
    rw [← BitVec.ofNat_add]; congr 1
  let s1 := execInstrBr s (.ADDI .x5 .x0 4095)
  let s2 := execInstrBr s1 (.XOR .x10 .x10 .x5)
  let s3 := execInstrBr s2 (.XOR .x11 .x11 .x5)
  let s4 := execInstrBr s3 (.XOR .x12 .x12 .x5)
  let s5 := execInstrBr s4 (.XOR .x13 .x13 .x5)
  let s6 := execInstrBr s5 (.ADDI .x10 .x10 1)
  let s7 := execInstrBr s6 (.SLTIU .x6 .x10 1)
  let s8 := execInstrBr s7 (.ADD .x11 .x11 .x6)
  let s9 := execInstrBr s8 (.SLTU .x6 .x11 .x6)
  let s10 := execInstrBr s9 (.ADD .x12 .x12 .x6)
  let s11 := execInstrBr s10 (.SLTU .x6 .x12 .x6)
  let s12 := execInstrBr s11 (.ADD .x13 .x13 .x6)
  have p1 := pc_adv s idx hpc; have p2 := pc_adv s1 (idx+1) p1
  have p3 := pc_adv s2 (idx+2) p2; have p4 := pc_adv s3 (idx+3) p3
  have p5 := pc_adv s4 (idx+4) p4; have p6 := pc_adv s5 (idx+5) p5
  have p7 := pc_adv s6 (idx+6) p6; have p8 := pc_adv s7 (idx+7) p7
  have p9 := pc_adv s8 (idx+8) p8; have p10 := pc_adv s9 (idx+9) p9
  have p11 := pc_adv s10 (idx+10) p10; have p12 := pc_adv s11 (idx+11) p11
  have hall := (pure_step_exec (regions := regions) (by omega) hpc d0)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p1 d1)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p2 d2)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p3 d3)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p4 d4)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p5 d5)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p6 d6)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p7 d7)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p8 d8)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p9 d9)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p10 d10)
    |>.thenDo (pure_step_exec (regions := regions) (by omega) p11 d11)
  refine ⟨s12, by simpa only [instructionCycles, Nat.reduceAdd] using hall, p12, ?_, ?_, ?_⟩
  · simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr, MachineState.setReg, MachineState.setPC]
  · have hse1 : signExtend12 (4095 : BitVec 12) = BitVec.ofInt 64 (-1) := by decide
    have hse2 : signExtend12 (1 : BitVec 12) = 1#64 := by decide
    have hreg : s12.getReg .x10 = ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) ∧
        s12.getReg .x11 = ((s.getReg .x11 ^^^ BitVec.ofInt 64 (-1)) +
          if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64) ∧
        s12.getReg .x12 = ((s.getReg .x12 ^^^ BitVec.ofInt 64 (-1)) +
          if BitVec.ult ((s.getReg .x11 ^^^ BitVec.ofInt 64 (-1)) +
            if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64)
            (if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64) then 1#64 else 0#64) ∧
        s12.getReg .x13 = ((s.getReg .x13 ^^^ BitVec.ofInt 64 (-1)) +
          if BitVec.ult ((s.getReg .x12 ^^^ BitVec.ofInt 64 (-1)) +
            if BitVec.ult ((s.getReg .x11 ^^^ BitVec.ofInt 64 (-1)) +
              if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64)
              (if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64) then 1#64 else 0#64)
            (if BitVec.ult ((s.getReg .x11 ^^^ BitVec.ofInt 64 (-1)) +
              if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64)
              (if BitVec.ult ((s.getReg .x10 ^^^ BitVec.ofInt 64 (-1)) + 1#64) 1#64 then 1#64 else 0#64) then 1#64 else 0#64) then 1#64 else 0#64) := by
      simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
        MachineState.getReg, MachineState.setReg, MachineState.setPC, hse1, hse2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [BitVec.ult]
    rw [hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2]
    exact neg256_spec (s.getReg .x10) (s.getReg .x11) (s.getReg .x12) (s.getReg .x13)
  · intro r h10 h11 h12 h13 h5 h6
    simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC, h10, h11, h12, h13, h5, h6]

/-- Unsigned 256-bit negation of a signed integer `x ∈ (-HALF256, HALF256)`:
`toI256 x` negated yields `-toI256 x` cleanly (since `|x| < HALF256`). -/
theorem toU256_neg_of_neg {a0 a1 a2 a3 : Limb}
    (hlt : toI256 a0 a1 a2 a3 < 0) (hlo : -(HALF256 : Int) < toI256 a0 a1 a2 a3) :
    (B256 - toU256 a0 a1 a2 a3) % B256 = (toI256 a0 a1 a2 a3).natAbs := by
  have h1 := toU256_lt a0 a1 a2 a3
  have ha_ge : HALF256 ≤ toU256 a0 a1 a2 a3 := by
    unfold toI256 at hlt; dsimp only at hlt
    split_ifs at hlt with h
    · omega
    · unfold HALF256 B256 at *; omega
  have hpos : 0 < toU256 a0 a1 a2 a3 := by unfold HALF256 at ha_ge; omega
  have hmod : (B256 - toU256 a0 a1 a2 a3) % B256 = B256 - toU256 a0 a1 a2 a3 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  unfold toI256 HALF256 B256 at *
  dsimp only
  rw [ite_eq_right (by omega)]; omega

theorem toI256_of_neg_nat {a0 a1 a2 a3 : Limb} {q : Nat} (hq : q < HALF256)
    (hu : toU256 a0 a1 a2 a3 = (B256 - q) % B256) :
    toI256 a0 a1 a2 a3 = -(q : Int) := by
  unfold toI256 HALF256 B256 at *
  rw [hu]; dsimp only
  by_cases hz : q = 0
  · subst hz; simp
  · have hmod : (2 ^ 256 - q) % 2 ^ 256 = 2 ^ 256 - q := Nat.mod_eq_of_lt (by omega)
    rw [hmod, ite_eq_right (by omega)]; omega


end HermiteSVP.Dim4
