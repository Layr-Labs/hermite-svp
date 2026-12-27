import Submission.Rank4CofactorSteps

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem subprod_437 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 437)
     :
    ∃ s', GuardedRuns regions s s' 8 12 ∧
      s'.pc = pcAt 445 ∧
      s'.getReg .x27 = (((s.getReg .x18) * (s.getReg .x19)) - ((s.getReg .x21) * (s.getReg .x21))) ∧
      s'.getReg .x28 = (((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64)) ∧
      s'.getReg .x29 = ((s.getReg .x21) * (s.getReg .x21)) ∧
      s'.getReg .x30 = (rv64_mulh (s.getReg .x21) (s.getReg .x21)) ∧
      s'.getReg .x31 = (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64) ∧
      (∀ r : Reg, r ∉ ([.x27, .x28, .x29, .x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x27 ((s.getReg .x18) * (s.getReg .x19))).setPC (pcAt 438))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 437) (rd := .x27) (rs1 := .x18) (rs2 := .x19) (by decide) hpc rfl (show s.getReg .x18 = (s.getReg .x18) by rfl) (show s.getReg .x19 = (s.getReg .x19) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x27) (v := ((s.getReg .x18) * (s.getReg .x19))) (p := pcAt 438) (by decide)
  have w1 : s1.getReg .x27 = ((s.getReg .x18) * (s.getReg .x19)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x27 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x28 (rv64_mulh (s.getReg .x18) (s.getReg .x19))).setPC (pcAt 439))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulh (regions := regions) (s := s1) (idx := 438) (rd := .x28) (rs1 := .x18) (rs2 := .x19) (by decide) rfl rfl (show s1.getReg .x18 = (s.getReg .x18) from (f1 .x18 (by decide))) (show s1.getReg .x19 = (s.getReg .x19) from (f1 .x19 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x28) (v := (rv64_mulh (s.getReg .x18) (s.getReg .x19))) (p := pcAt 439) (by decide)
  have w2 : s2.getReg .x28 = (rv64_mulh (s.getReg .x18) (s.getReg .x19)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x28 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x29 ((s.getReg .x21) * (s.getReg .x21))).setPC (pcAt 440))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 439) (rd := .x29) (rs1 := .x21) (rs2 := .x21) (by decide) rfl rfl (show s2.getReg .x21 = (s.getReg .x21) from (Eq.trans (f2 .x21 (by decide)) (f1 .x21 (by decide)))) (show s2.getReg .x21 = (s.getReg .x21) from (Eq.trans (f2 .x21 (by decide)) (f1 .x21 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x29) (v := ((s.getReg .x21) * (s.getReg .x21))) (p := pcAt 440) (by decide)
  have w3 : s3.getReg .x29 = ((s.getReg .x21) * (s.getReg .x21)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x29 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x30 (rv64_mulh (s.getReg .x21) (s.getReg .x21))).setPC (pcAt 441))
  have r4 : GuardedRuns regions s3 s4 1 2 :=
    step_mulh (regions := regions) (s := s3) (idx := 440) (rd := .x30) (rs1 := .x21) (rs2 := .x21) (by decide) rfl rfl (show s3.getReg .x21 = (s.getReg .x21) from (Eq.trans (f3 .x21 (by decide)) (Eq.trans (f2 .x21 (by decide)) (f1 .x21 (by decide))))) (show s3.getReg .x21 = (s.getReg .x21) from (Eq.trans (f3 .x21 (by decide)) (Eq.trans (f2 .x21 (by decide)) (f1 .x21 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x30) (v := (rv64_mulh (s.getReg .x21) (s.getReg .x21))) (p := pcAt 441) (by decide)
  have w4 : s4.getReg .x30 = (rv64_mulh (s.getReg .x21) (s.getReg .x21)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x30 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x31 (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64)).setPC (pcAt 442))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_sltu (regions := regions) (s := s4) (idx := 441) (rd := .x31) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s4.getReg .x27 = ((s.getReg .x18) * (s.getReg .x19)) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1)))) (show s4.getReg .x29 = ((s.getReg .x21) * (s.getReg .x21)) from (Eq.trans (f4 .x29 (by decide)) w3))
  have sp5 := reg_write_spec (s := s4) (rd := .x31) (v := (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64)) (p := pcAt 442) (by decide)
  have w5 : s5.getReg .x31 = (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64) := sp5.2.1
  have f5 : ∀ r, r ≠ .x31 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x27 (((s.getReg .x18) * (s.getReg .x19)) - ((s.getReg .x21) * (s.getReg .x21)))).setPC (pcAt 443))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sub (regions := regions) (s := s5) (idx := 442) (rd := .x27) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x18) * (s.getReg .x19)) from (Eq.trans (f5 .x27 (by decide)) (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1))))) (show s5.getReg .x29 = ((s.getReg .x21) * (s.getReg .x21)) from (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))
  have sp6 := reg_write_spec (s := s5) (rd := .x27) (v := (((s.getReg .x18) * (s.getReg .x19)) - ((s.getReg .x21) * (s.getReg .x21)))) (p := pcAt 443) (by decide)
  have w6 : s6.getReg .x27 = (((s.getReg .x18) * (s.getReg .x19)) - ((s.getReg .x21) * (s.getReg .x21))) := sp6.2.1
  have f6 : ∀ r, r ≠ .x27 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21)))).setPC (pcAt 444))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_sub (regions := regions) (s := s6) (idx := 443) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) rfl rfl (show s6.getReg .x28 = (rv64_mulh (s.getReg .x18) (s.getReg .x19)) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) w2))))) (show s6.getReg .x30 = (rv64_mulh (s.getReg .x21) (s.getReg .x21)) from (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21)))) (p := pcAt 444) (by decide)
  have w7 : s7.getReg .x28 = ((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64))).setPC (pcAt 445))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_sub (regions := regions) (s := s7) (idx := 444) (rd := .x28) (rs1 := .x28) (rs2 := .x31) (by decide) rfl rfl (show s7.getReg .x28 = ((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21))) from w7) (show s7.getReg .x31 = (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64) from (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64))) (p := pcAt 445) (by decide)
  have w8 : s8.getReg .x28 = (((rv64_mulh (s.getReg .x18) (s.getReg .x19)) - (rv64_mulh (s.getReg .x21) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x19)).ult ((s.getReg .x21) * (s.getReg .x21)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) w6))
  · exact w8
  · exact (Eq.trans (f8 .x29 (by decide)) (Eq.trans (f7 .x29 (by decide)) (Eq.trans (f6 .x29 (by decide)) (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))))
  · exact (Eq.trans (f8 .x30 (by decide)) (Eq.trans (f7 .x30 (by decide)) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4))))
  · exact (Eq.trans (f8 .x31 (by decide)) (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h27) (Eq.trans (f5 r h31) (Eq.trans (f4 r h30) (Eq.trans (f3 r h29) (Eq.trans (f2 r h28) (f1 r h27))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem subprod_447 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 447)
     :
    ∃ s', GuardedRuns regions s s' 8 12 ∧
      s'.pc = pcAt 455 ∧
      s'.getReg .x27 = (((s.getReg .x21) * (s.getReg .x23)) - ((s.getReg .x19) * (s.getReg .x22))) ∧
      s'.getReg .x28 = (((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22))) - (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64)) ∧
      s'.getReg .x29 = ((s.getReg .x19) * (s.getReg .x22)) ∧
      s'.getReg .x30 = (rv64_mulh (s.getReg .x19) (s.getReg .x22)) ∧
      s'.getReg .x31 = (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64) ∧
      (∀ r : Reg, r ∉ ([.x27, .x28, .x29, .x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x27 ((s.getReg .x21) * (s.getReg .x23))).setPC (pcAt 448))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 447) (rd := .x27) (rs1 := .x21) (rs2 := .x23) (by decide) hpc rfl (show s.getReg .x21 = (s.getReg .x21) by rfl) (show s.getReg .x23 = (s.getReg .x23) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x27) (v := ((s.getReg .x21) * (s.getReg .x23))) (p := pcAt 448) (by decide)
  have w1 : s1.getReg .x27 = ((s.getReg .x21) * (s.getReg .x23)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x27 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x28 (rv64_mulh (s.getReg .x21) (s.getReg .x23))).setPC (pcAt 449))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulh (regions := regions) (s := s1) (idx := 448) (rd := .x28) (rs1 := .x21) (rs2 := .x23) (by decide) rfl rfl (show s1.getReg .x21 = (s.getReg .x21) from (f1 .x21 (by decide))) (show s1.getReg .x23 = (s.getReg .x23) from (f1 .x23 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x28) (v := (rv64_mulh (s.getReg .x21) (s.getReg .x23))) (p := pcAt 449) (by decide)
  have w2 : s2.getReg .x28 = (rv64_mulh (s.getReg .x21) (s.getReg .x23)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x28 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x29 ((s.getReg .x19) * (s.getReg .x22))).setPC (pcAt 450))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 449) (rd := .x29) (rs1 := .x19) (rs2 := .x22) (by decide) rfl rfl (show s2.getReg .x19 = (s.getReg .x19) from (Eq.trans (f2 .x19 (by decide)) (f1 .x19 (by decide)))) (show s2.getReg .x22 = (s.getReg .x22) from (Eq.trans (f2 .x22 (by decide)) (f1 .x22 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x29) (v := ((s.getReg .x19) * (s.getReg .x22))) (p := pcAt 450) (by decide)
  have w3 : s3.getReg .x29 = ((s.getReg .x19) * (s.getReg .x22)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x29 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x30 (rv64_mulh (s.getReg .x19) (s.getReg .x22))).setPC (pcAt 451))
  have r4 : GuardedRuns regions s3 s4 1 2 :=
    step_mulh (regions := regions) (s := s3) (idx := 450) (rd := .x30) (rs1 := .x19) (rs2 := .x22) (by decide) rfl rfl (show s3.getReg .x19 = (s.getReg .x19) from (Eq.trans (f3 .x19 (by decide)) (Eq.trans (f2 .x19 (by decide)) (f1 .x19 (by decide))))) (show s3.getReg .x22 = (s.getReg .x22) from (Eq.trans (f3 .x22 (by decide)) (Eq.trans (f2 .x22 (by decide)) (f1 .x22 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x30) (v := (rv64_mulh (s.getReg .x19) (s.getReg .x22))) (p := pcAt 451) (by decide)
  have w4 : s4.getReg .x30 = (rv64_mulh (s.getReg .x19) (s.getReg .x22)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x30 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x31 (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64)).setPC (pcAt 452))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_sltu (regions := regions) (s := s4) (idx := 451) (rd := .x31) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s4.getReg .x27 = ((s.getReg .x21) * (s.getReg .x23)) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1)))) (show s4.getReg .x29 = ((s.getReg .x19) * (s.getReg .x22)) from (Eq.trans (f4 .x29 (by decide)) w3))
  have sp5 := reg_write_spec (s := s4) (rd := .x31) (v := (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64)) (p := pcAt 452) (by decide)
  have w5 : s5.getReg .x31 = (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64) := sp5.2.1
  have f5 : ∀ r, r ≠ .x31 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x27 (((s.getReg .x21) * (s.getReg .x23)) - ((s.getReg .x19) * (s.getReg .x22)))).setPC (pcAt 453))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sub (regions := regions) (s := s5) (idx := 452) (rd := .x27) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x21) * (s.getReg .x23)) from (Eq.trans (f5 .x27 (by decide)) (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1))))) (show s5.getReg .x29 = ((s.getReg .x19) * (s.getReg .x22)) from (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))
  have sp6 := reg_write_spec (s := s5) (rd := .x27) (v := (((s.getReg .x21) * (s.getReg .x23)) - ((s.getReg .x19) * (s.getReg .x22)))) (p := pcAt 453) (by decide)
  have w6 : s6.getReg .x27 = (((s.getReg .x21) * (s.getReg .x23)) - ((s.getReg .x19) * (s.getReg .x22))) := sp6.2.1
  have f6 : ∀ r, r ≠ .x27 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22)))).setPC (pcAt 454))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_sub (regions := regions) (s := s6) (idx := 453) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) rfl rfl (show s6.getReg .x28 = (rv64_mulh (s.getReg .x21) (s.getReg .x23)) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) w2))))) (show s6.getReg .x30 = (rv64_mulh (s.getReg .x19) (s.getReg .x22)) from (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22)))) (p := pcAt 454) (by decide)
  have w7 : s7.getReg .x28 = ((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22))) - (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64))).setPC (pcAt 455))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_sub (regions := regions) (s := s7) (idx := 454) (rd := .x28) (rs1 := .x28) (rs2 := .x31) (by decide) rfl rfl (show s7.getReg .x28 = ((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22))) from w7) (show s7.getReg .x31 = (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64) from (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22))) - (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64))) (p := pcAt 455) (by decide)
  have w8 : s8.getReg .x28 = (((rv64_mulh (s.getReg .x21) (s.getReg .x23)) - (rv64_mulh (s.getReg .x19) (s.getReg .x22))) - (if ((s.getReg .x21) * (s.getReg .x23)).ult ((s.getReg .x19) * (s.getReg .x22)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) w6))
  · exact w8
  · exact (Eq.trans (f8 .x29 (by decide)) (Eq.trans (f7 .x29 (by decide)) (Eq.trans (f6 .x29 (by decide)) (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))))
  · exact (Eq.trans (f8 .x30 (by decide)) (Eq.trans (f7 .x30 (by decide)) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4))))
  · exact (Eq.trans (f8 .x31 (by decide)) (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h27) (Eq.trans (f5 r h31) (Eq.trans (f4 r h30) (Eq.trans (f3 r h29) (Eq.trans (f2 r h28) (f1 r h27))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem subprod_457 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 457)
     :
    ∃ s', GuardedRuns regions s s' 8 12 ∧
      s'.pc = pcAt 465 ∧
      s'.getReg .x27 = (((s.getReg .x21) * (s.getReg .x22)) - ((s.getReg .x18) * (s.getReg .x23))) ∧
      s'.getReg .x28 = (((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23))) - (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64)) ∧
      s'.getReg .x29 = ((s.getReg .x18) * (s.getReg .x23)) ∧
      s'.getReg .x30 = (rv64_mulh (s.getReg .x18) (s.getReg .x23)) ∧
      s'.getReg .x31 = (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64) ∧
      (∀ r : Reg, r ∉ ([.x27, .x28, .x29, .x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x27 ((s.getReg .x21) * (s.getReg .x22))).setPC (pcAt 458))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 457) (rd := .x27) (rs1 := .x21) (rs2 := .x22) (by decide) hpc rfl (show s.getReg .x21 = (s.getReg .x21) by rfl) (show s.getReg .x22 = (s.getReg .x22) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x27) (v := ((s.getReg .x21) * (s.getReg .x22))) (p := pcAt 458) (by decide)
  have w1 : s1.getReg .x27 = ((s.getReg .x21) * (s.getReg .x22)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x27 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x28 (rv64_mulh (s.getReg .x21) (s.getReg .x22))).setPC (pcAt 459))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulh (regions := regions) (s := s1) (idx := 458) (rd := .x28) (rs1 := .x21) (rs2 := .x22) (by decide) rfl rfl (show s1.getReg .x21 = (s.getReg .x21) from (f1 .x21 (by decide))) (show s1.getReg .x22 = (s.getReg .x22) from (f1 .x22 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x28) (v := (rv64_mulh (s.getReg .x21) (s.getReg .x22))) (p := pcAt 459) (by decide)
  have w2 : s2.getReg .x28 = (rv64_mulh (s.getReg .x21) (s.getReg .x22)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x28 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x29 ((s.getReg .x18) * (s.getReg .x23))).setPC (pcAt 460))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 459) (rd := .x29) (rs1 := .x18) (rs2 := .x23) (by decide) rfl rfl (show s2.getReg .x18 = (s.getReg .x18) from (Eq.trans (f2 .x18 (by decide)) (f1 .x18 (by decide)))) (show s2.getReg .x23 = (s.getReg .x23) from (Eq.trans (f2 .x23 (by decide)) (f1 .x23 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x29) (v := ((s.getReg .x18) * (s.getReg .x23))) (p := pcAt 460) (by decide)
  have w3 : s3.getReg .x29 = ((s.getReg .x18) * (s.getReg .x23)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x29 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x30 (rv64_mulh (s.getReg .x18) (s.getReg .x23))).setPC (pcAt 461))
  have r4 : GuardedRuns regions s3 s4 1 2 :=
    step_mulh (regions := regions) (s := s3) (idx := 460) (rd := .x30) (rs1 := .x18) (rs2 := .x23) (by decide) rfl rfl (show s3.getReg .x18 = (s.getReg .x18) from (Eq.trans (f3 .x18 (by decide)) (Eq.trans (f2 .x18 (by decide)) (f1 .x18 (by decide))))) (show s3.getReg .x23 = (s.getReg .x23) from (Eq.trans (f3 .x23 (by decide)) (Eq.trans (f2 .x23 (by decide)) (f1 .x23 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x30) (v := (rv64_mulh (s.getReg .x18) (s.getReg .x23))) (p := pcAt 461) (by decide)
  have w4 : s4.getReg .x30 = (rv64_mulh (s.getReg .x18) (s.getReg .x23)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x30 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x31 (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64)).setPC (pcAt 462))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_sltu (regions := regions) (s := s4) (idx := 461) (rd := .x31) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s4.getReg .x27 = ((s.getReg .x21) * (s.getReg .x22)) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1)))) (show s4.getReg .x29 = ((s.getReg .x18) * (s.getReg .x23)) from (Eq.trans (f4 .x29 (by decide)) w3))
  have sp5 := reg_write_spec (s := s4) (rd := .x31) (v := (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64)) (p := pcAt 462) (by decide)
  have w5 : s5.getReg .x31 = (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64) := sp5.2.1
  have f5 : ∀ r, r ≠ .x31 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x27 (((s.getReg .x21) * (s.getReg .x22)) - ((s.getReg .x18) * (s.getReg .x23)))).setPC (pcAt 463))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sub (regions := regions) (s := s5) (idx := 462) (rd := .x27) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x21) * (s.getReg .x22)) from (Eq.trans (f5 .x27 (by decide)) (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1))))) (show s5.getReg .x29 = ((s.getReg .x18) * (s.getReg .x23)) from (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))
  have sp6 := reg_write_spec (s := s5) (rd := .x27) (v := (((s.getReg .x21) * (s.getReg .x22)) - ((s.getReg .x18) * (s.getReg .x23)))) (p := pcAt 463) (by decide)
  have w6 : s6.getReg .x27 = (((s.getReg .x21) * (s.getReg .x22)) - ((s.getReg .x18) * (s.getReg .x23))) := sp6.2.1
  have f6 : ∀ r, r ≠ .x27 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23)))).setPC (pcAt 464))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_sub (regions := regions) (s := s6) (idx := 463) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) rfl rfl (show s6.getReg .x28 = (rv64_mulh (s.getReg .x21) (s.getReg .x22)) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) w2))))) (show s6.getReg .x30 = (rv64_mulh (s.getReg .x18) (s.getReg .x23)) from (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23)))) (p := pcAt 464) (by decide)
  have w7 : s7.getReg .x28 = ((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23))) - (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64))).setPC (pcAt 465))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_sub (regions := regions) (s := s7) (idx := 464) (rd := .x28) (rs1 := .x28) (rs2 := .x31) (by decide) rfl rfl (show s7.getReg .x28 = ((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23))) from w7) (show s7.getReg .x31 = (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64) from (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23))) - (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64))) (p := pcAt 465) (by decide)
  have w8 : s8.getReg .x28 = (((rv64_mulh (s.getReg .x21) (s.getReg .x22)) - (rv64_mulh (s.getReg .x18) (s.getReg .x23))) - (if ((s.getReg .x21) * (s.getReg .x22)).ult ((s.getReg .x18) * (s.getReg .x23)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) w6))
  · exact w8
  · exact (Eq.trans (f8 .x29 (by decide)) (Eq.trans (f7 .x29 (by decide)) (Eq.trans (f6 .x29 (by decide)) (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))))
  · exact (Eq.trans (f8 .x30 (by decide)) (Eq.trans (f7 .x30 (by decide)) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4))))
  · exact (Eq.trans (f8 .x31 (by decide)) (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h27) (Eq.trans (f5 r h31) (Eq.trans (f4 r h30) (Eq.trans (f3 r h29) (Eq.trans (f2 r h28) (f1 r h27))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem subprod_568 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 568)
     :
    ∃ s', GuardedRuns regions s s' 8 12 ∧
      s'.pc = pcAt 576 ∧
      s'.getReg .x27 = (((s.getReg .x18) * (s.getReg .x22)) - ((s.getReg .x19) * (s.getReg .x21))) ∧
      s'.getReg .x28 = (((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64)) ∧
      s'.getReg .x29 = ((s.getReg .x19) * (s.getReg .x21)) ∧
      s'.getReg .x30 = (rv64_mulh (s.getReg .x19) (s.getReg .x21)) ∧
      s'.getReg .x31 = (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64) ∧
      (∀ r : Reg, r ∉ ([.x27, .x28, .x29, .x30, .x31] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x27 ((s.getReg .x18) * (s.getReg .x22))).setPC (pcAt 569))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 568) (rd := .x27) (rs1 := .x18) (rs2 := .x22) (by decide) hpc rfl (show s.getReg .x18 = (s.getReg .x18) by rfl) (show s.getReg .x22 = (s.getReg .x22) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x27) (v := ((s.getReg .x18) * (s.getReg .x22))) (p := pcAt 569) (by decide)
  have w1 : s1.getReg .x27 = ((s.getReg .x18) * (s.getReg .x22)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x27 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x28 (rv64_mulh (s.getReg .x18) (s.getReg .x22))).setPC (pcAt 570))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulh (regions := regions) (s := s1) (idx := 569) (rd := .x28) (rs1 := .x18) (rs2 := .x22) (by decide) rfl rfl (show s1.getReg .x18 = (s.getReg .x18) from (f1 .x18 (by decide))) (show s1.getReg .x22 = (s.getReg .x22) from (f1 .x22 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x28) (v := (rv64_mulh (s.getReg .x18) (s.getReg .x22))) (p := pcAt 570) (by decide)
  have w2 : s2.getReg .x28 = (rv64_mulh (s.getReg .x18) (s.getReg .x22)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x28 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x29 ((s.getReg .x19) * (s.getReg .x21))).setPC (pcAt 571))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 570) (rd := .x29) (rs1 := .x19) (rs2 := .x21) (by decide) rfl rfl (show s2.getReg .x19 = (s.getReg .x19) from (Eq.trans (f2 .x19 (by decide)) (f1 .x19 (by decide)))) (show s2.getReg .x21 = (s.getReg .x21) from (Eq.trans (f2 .x21 (by decide)) (f1 .x21 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x29) (v := ((s.getReg .x19) * (s.getReg .x21))) (p := pcAt 571) (by decide)
  have w3 : s3.getReg .x29 = ((s.getReg .x19) * (s.getReg .x21)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x29 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x30 (rv64_mulh (s.getReg .x19) (s.getReg .x21))).setPC (pcAt 572))
  have r4 : GuardedRuns regions s3 s4 1 2 :=
    step_mulh (regions := regions) (s := s3) (idx := 571) (rd := .x30) (rs1 := .x19) (rs2 := .x21) (by decide) rfl rfl (show s3.getReg .x19 = (s.getReg .x19) from (Eq.trans (f3 .x19 (by decide)) (Eq.trans (f2 .x19 (by decide)) (f1 .x19 (by decide))))) (show s3.getReg .x21 = (s.getReg .x21) from (Eq.trans (f3 .x21 (by decide)) (Eq.trans (f2 .x21 (by decide)) (f1 .x21 (by decide)))))
  have sp4 := reg_write_spec (s := s3) (rd := .x30) (v := (rv64_mulh (s.getReg .x19) (s.getReg .x21))) (p := pcAt 572) (by decide)
  have w4 : s4.getReg .x30 = (rv64_mulh (s.getReg .x19) (s.getReg .x21)) := sp4.2.1
  have f4 : ∀ r, r ≠ .x30 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x31 (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64)).setPC (pcAt 573))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_sltu (regions := regions) (s := s4) (idx := 572) (rd := .x31) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s4.getReg .x27 = ((s.getReg .x18) * (s.getReg .x22)) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1)))) (show s4.getReg .x29 = ((s.getReg .x19) * (s.getReg .x21)) from (Eq.trans (f4 .x29 (by decide)) w3))
  have sp5 := reg_write_spec (s := s4) (rd := .x31) (v := (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64)) (p := pcAt 573) (by decide)
  have w5 : s5.getReg .x31 = (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64) := sp5.2.1
  have f5 : ∀ r, r ≠ .x31 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x27 (((s.getReg .x18) * (s.getReg .x22)) - ((s.getReg .x19) * (s.getReg .x21)))).setPC (pcAt 574))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sub (regions := regions) (s := s5) (idx := 573) (rd := .x27) (rs1 := .x27) (rs2 := .x29) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x18) * (s.getReg .x22)) from (Eq.trans (f5 .x27 (by decide)) (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) w1))))) (show s5.getReg .x29 = ((s.getReg .x19) * (s.getReg .x21)) from (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))
  have sp6 := reg_write_spec (s := s5) (rd := .x27) (v := (((s.getReg .x18) * (s.getReg .x22)) - ((s.getReg .x19) * (s.getReg .x21)))) (p := pcAt 574) (by decide)
  have w6 : s6.getReg .x27 = (((s.getReg .x18) * (s.getReg .x22)) - ((s.getReg .x19) * (s.getReg .x21))) := sp6.2.1
  have f6 : ∀ r, r ≠ .x27 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21)))).setPC (pcAt 575))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_sub (regions := regions) (s := s6) (idx := 574) (rd := .x28) (rs1 := .x28) (rs2 := .x30) (by decide) rfl rfl (show s6.getReg .x28 = (rv64_mulh (s.getReg .x18) (s.getReg .x22)) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) w2))))) (show s6.getReg .x30 = (rv64_mulh (s.getReg .x19) (s.getReg .x21)) from (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21)))) (p := pcAt 575) (by decide)
  have w7 : s7.getReg .x28 = ((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64))).setPC (pcAt 576))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_sub (regions := regions) (s := s7) (idx := 575) (rd := .x28) (rs1 := .x28) (rs2 := .x31) (by decide) rfl rfl (show s7.getReg .x28 = ((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21))) from w7) (show s7.getReg .x31 = (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64) from (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64))) (p := pcAt 576) (by decide)
  have w8 : s8.getReg .x28 = (((rv64_mulh (s.getReg .x18) (s.getReg .x22)) - (rv64_mulh (s.getReg .x19) (s.getReg .x21))) - (if ((s.getReg .x18) * (s.getReg .x22)).ult ((s.getReg .x19) * (s.getReg .x21)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) w6))
  · exact w8
  · exact (Eq.trans (f8 .x29 (by decide)) (Eq.trans (f7 .x29 (by decide)) (Eq.trans (f6 .x29 (by decide)) (Eq.trans (f5 .x29 (by decide)) (Eq.trans (f4 .x29 (by decide)) w3)))))
  · exact (Eq.trans (f8 .x30 (by decide)) (Eq.trans (f7 .x30 (by decide)) (Eq.trans (f6 .x30 (by decide)) (Eq.trans (f5 .x30 (by decide)) w4))))
  · exact (Eq.trans (f8 .x31 (by decide)) (Eq.trans (f7 .x31 (by decide)) (Eq.trans (f6 .x31 (by decide)) w5)))
  · intro r hr
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h27) (Eq.trans (f5 r h31) (Eq.trans (f4 r h30) (Eq.trans (f3 r h29) (Eq.trans (f2 r h28) (f1 r h27))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem cofmac_472 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 472)
     :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt 480 ∧
      s'.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) ∧
      s'.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) ∧
      s'.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) ∧
      s'.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x7, .x10, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x6 ((s.getReg .x29) * (s.getReg .x31))).setPC (pcAt 473))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 472) (rd := .x6) (rs1 := .x29) (rs2 := .x31) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl) (show s.getReg .x31 = (s.getReg .x31) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x6) (v := ((s.getReg .x29) * (s.getReg .x31))) (p := pcAt 473) (by decide)
  have w1 : s1.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x7 (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))).setPC (pcAt 474))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulhsu (regions := regions) (s := s1) (idx := 473) (rd := .x7) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x31 = (s.getReg .x31) from (f1 .x31 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x7) (v := (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))) (p := pcAt 474) (by decide)
  have w2 : s2.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x10 ((s.getReg .x30) * (s.getReg .x31))).setPC (pcAt 475))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 474) (rd := .x10) (rs1 := .x30) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x30 = (s.getReg .x30) from (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))) (show s2.getReg .x31 = (s.getReg .x31) from (Eq.trans (f2 .x31 (by decide)) (f1 .x31 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x10) (v := ((s.getReg .x30) * (s.getReg .x31))) (p := pcAt 475) (by decide)
  have w3 : s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x10 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x7 ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))).setPC (pcAt 476))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 475) (rd := .x7) (rs1 := .x7) (rs2 := .x10) (by decide) rfl rfl (show s3.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) from (Eq.trans (f3 .x7 (by decide)) w2)) (show s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) from w3)
  have sp4 := reg_write_spec (s := s3) (rd := .x7) (v := ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) (p := pcAt 476) (by decide)
  have w4 : s4.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x7 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x27 ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))).setPC (pcAt 477))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 476) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))) (show s4.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1))))
  have sp5 := reg_write_spec (s := s4) (rd := .x27) (v := ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))) (p := pcAt 477) (by decide)
  have w5 : s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x27 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x10 (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)).setPC (pcAt 478))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sltu (regions := regions) (s := s5) (idx := 477) (rd := .x10) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) from w5) (show s5.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))
  have sp6 := reg_write_spec (s := s5) (rd := .x10) (v := (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) (p := pcAt 478) (by decide)
  have w6 : s6.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) := sp6.2.1
  have f6 : ∀ r, r ≠ .x10 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))).setPC (pcAt 479))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_add (regions := regions) (s := s6) (idx := 478) (rd := .x28) (rs1 := .x28) (rs2 := .x7) (by decide) rfl rfl (show s6.getReg .x28 = (s.getReg .x28) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))) (show s6.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) from (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))) (p := pcAt 479) (by decide)
  have w7 : s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))).setPC (pcAt 480))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_add (regions := regions) (s := s7) (idx := 479) (rd := .x28) (rs1 := .x28) (rs2 := .x10) (by decide) rfl rfl (show s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) from w7) (show s7.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) from (Eq.trans (f7 .x10 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))) (p := pcAt 480) (by decide)
  have w8 : s8.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x6 (by decide)) (Eq.trans (f7 .x6 (by decide)) (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))))
  · exact (Eq.trans (f8 .x7 (by decide)) (Eq.trans (f7 .x7 (by decide)) (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4))))
  · exact (Eq.trans (f8 .x10 (by decide)) (Eq.trans (f7 .x10 (by decide)) w6))
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) (Eq.trans (f6 .x27 (by decide)) w5)))
  · exact w8
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h7 : r ≠ .x7 := by intro h; apply hr; simp [h]
    have h10 : r ≠ .x10 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h10) (Eq.trans (f5 r h27) (Eq.trans (f4 r h7) (Eq.trans (f3 r h10) (Eq.trans (f2 r h7) (f1 r h6))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem cofmac_483 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 483)
     :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt 491 ∧
      s'.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) ∧
      s'.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) ∧
      s'.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) ∧
      s'.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x7, .x10, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x6 ((s.getReg .x29) * (s.getReg .x31))).setPC (pcAt 484))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 483) (rd := .x6) (rs1 := .x29) (rs2 := .x31) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl) (show s.getReg .x31 = (s.getReg .x31) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x6) (v := ((s.getReg .x29) * (s.getReg .x31))) (p := pcAt 484) (by decide)
  have w1 : s1.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x7 (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))).setPC (pcAt 485))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulhsu (regions := regions) (s := s1) (idx := 484) (rd := .x7) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x31 = (s.getReg .x31) from (f1 .x31 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x7) (v := (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))) (p := pcAt 485) (by decide)
  have w2 : s2.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x10 ((s.getReg .x30) * (s.getReg .x31))).setPC (pcAt 486))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 485) (rd := .x10) (rs1 := .x30) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x30 = (s.getReg .x30) from (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))) (show s2.getReg .x31 = (s.getReg .x31) from (Eq.trans (f2 .x31 (by decide)) (f1 .x31 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x10) (v := ((s.getReg .x30) * (s.getReg .x31))) (p := pcAt 486) (by decide)
  have w3 : s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x10 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x7 ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))).setPC (pcAt 487))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 486) (rd := .x7) (rs1 := .x7) (rs2 := .x10) (by decide) rfl rfl (show s3.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) from (Eq.trans (f3 .x7 (by decide)) w2)) (show s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) from w3)
  have sp4 := reg_write_spec (s := s3) (rd := .x7) (v := ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) (p := pcAt 487) (by decide)
  have w4 : s4.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x7 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x27 ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))).setPC (pcAt 488))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 487) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))) (show s4.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1))))
  have sp5 := reg_write_spec (s := s4) (rd := .x27) (v := ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))) (p := pcAt 488) (by decide)
  have w5 : s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x27 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x10 (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)).setPC (pcAt 489))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sltu (regions := regions) (s := s5) (idx := 488) (rd := .x10) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) from w5) (show s5.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))
  have sp6 := reg_write_spec (s := s5) (rd := .x10) (v := (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) (p := pcAt 489) (by decide)
  have w6 : s6.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) := sp6.2.1
  have f6 : ∀ r, r ≠ .x10 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))).setPC (pcAt 490))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_add (regions := regions) (s := s6) (idx := 489) (rd := .x28) (rs1 := .x28) (rs2 := .x7) (by decide) rfl rfl (show s6.getReg .x28 = (s.getReg .x28) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))) (show s6.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) from (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))) (p := pcAt 490) (by decide)
  have w7 : s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))).setPC (pcAt 491))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_add (regions := regions) (s := s7) (idx := 490) (rd := .x28) (rs1 := .x28) (rs2 := .x10) (by decide) rfl rfl (show s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) from w7) (show s7.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) from (Eq.trans (f7 .x10 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))) (p := pcAt 491) (by decide)
  have w8 : s8.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x6 (by decide)) (Eq.trans (f7 .x6 (by decide)) (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))))
  · exact (Eq.trans (f8 .x7 (by decide)) (Eq.trans (f7 .x7 (by decide)) (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4))))
  · exact (Eq.trans (f8 .x10 (by decide)) (Eq.trans (f7 .x10 (by decide)) w6))
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) (Eq.trans (f6 .x27 (by decide)) w5)))
  · exact w8
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h7 : r ≠ .x7 := by intro h; apply hr; simp [h]
    have h10 : r ≠ .x10 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h10) (Eq.trans (f5 r h27) (Eq.trans (f4 r h7) (Eq.trans (f3 r h10) (Eq.trans (f2 r h7) (f1 r h6))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem cofmac_494 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 494)
     :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt 502 ∧
      s'.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) ∧
      s'.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) ∧
      s'.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) ∧
      s'.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x7, .x10, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x6 ((s.getReg .x29) * (s.getReg .x31))).setPC (pcAt 495))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 494) (rd := .x6) (rs1 := .x29) (rs2 := .x31) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl) (show s.getReg .x31 = (s.getReg .x31) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x6) (v := ((s.getReg .x29) * (s.getReg .x31))) (p := pcAt 495) (by decide)
  have w1 : s1.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x7 (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))).setPC (pcAt 496))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulhsu (regions := regions) (s := s1) (idx := 495) (rd := .x7) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x31 = (s.getReg .x31) from (f1 .x31 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x7) (v := (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))) (p := pcAt 496) (by decide)
  have w2 : s2.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x10 ((s.getReg .x30) * (s.getReg .x31))).setPC (pcAt 497))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 496) (rd := .x10) (rs1 := .x30) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x30 = (s.getReg .x30) from (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))) (show s2.getReg .x31 = (s.getReg .x31) from (Eq.trans (f2 .x31 (by decide)) (f1 .x31 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x10) (v := ((s.getReg .x30) * (s.getReg .x31))) (p := pcAt 497) (by decide)
  have w3 : s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x10 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x7 ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))).setPC (pcAt 498))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 497) (rd := .x7) (rs1 := .x7) (rs2 := .x10) (by decide) rfl rfl (show s3.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) from (Eq.trans (f3 .x7 (by decide)) w2)) (show s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) from w3)
  have sp4 := reg_write_spec (s := s3) (rd := .x7) (v := ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) (p := pcAt 498) (by decide)
  have w4 : s4.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x7 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x27 ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))).setPC (pcAt 499))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 498) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))) (show s4.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1))))
  have sp5 := reg_write_spec (s := s4) (rd := .x27) (v := ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))) (p := pcAt 499) (by decide)
  have w5 : s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x27 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x10 (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)).setPC (pcAt 500))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sltu (regions := regions) (s := s5) (idx := 499) (rd := .x10) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) from w5) (show s5.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))
  have sp6 := reg_write_spec (s := s5) (rd := .x10) (v := (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) (p := pcAt 500) (by decide)
  have w6 : s6.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) := sp6.2.1
  have f6 : ∀ r, r ≠ .x10 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))).setPC (pcAt 501))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_add (regions := regions) (s := s6) (idx := 500) (rd := .x28) (rs1 := .x28) (rs2 := .x7) (by decide) rfl rfl (show s6.getReg .x28 = (s.getReg .x28) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))) (show s6.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) from (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))) (p := pcAt 501) (by decide)
  have w7 : s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))).setPC (pcAt 502))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_add (regions := regions) (s := s7) (idx := 501) (rd := .x28) (rs1 := .x28) (rs2 := .x10) (by decide) rfl rfl (show s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) from w7) (show s7.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) from (Eq.trans (f7 .x10 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))) (p := pcAt 502) (by decide)
  have w8 : s8.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x6 (by decide)) (Eq.trans (f7 .x6 (by decide)) (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))))
  · exact (Eq.trans (f8 .x7 (by decide)) (Eq.trans (f7 .x7 (by decide)) (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4))))
  · exact (Eq.trans (f8 .x10 (by decide)) (Eq.trans (f7 .x10 (by decide)) w6))
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) (Eq.trans (f6 .x27 (by decide)) w5)))
  · exact w8
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h7 : r ≠ .x7 := by intro h; apply hr; simp [h]
    have h10 : r ≠ .x10 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h10) (Eq.trans (f5 r h27) (Eq.trans (f4 r h7) (Eq.trans (f3 r h10) (Eq.trans (f2 r h7) (f1 r h6))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem cofmac_509 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 509)
     :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt 517 ∧
      s'.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) ∧
      s'.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) ∧
      s'.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) ∧
      s'.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x7, .x10, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x6 ((s.getReg .x29) * (s.getReg .x31))).setPC (pcAt 510))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 509) (rd := .x6) (rs1 := .x29) (rs2 := .x31) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl) (show s.getReg .x31 = (s.getReg .x31) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x6) (v := ((s.getReg .x29) * (s.getReg .x31))) (p := pcAt 510) (by decide)
  have w1 : s1.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x7 (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))).setPC (pcAt 511))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulhsu (regions := regions) (s := s1) (idx := 510) (rd := .x7) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x31 = (s.getReg .x31) from (f1 .x31 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x7) (v := (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))) (p := pcAt 511) (by decide)
  have w2 : s2.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x10 ((s.getReg .x30) * (s.getReg .x31))).setPC (pcAt 512))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 511) (rd := .x10) (rs1 := .x30) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x30 = (s.getReg .x30) from (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))) (show s2.getReg .x31 = (s.getReg .x31) from (Eq.trans (f2 .x31 (by decide)) (f1 .x31 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x10) (v := ((s.getReg .x30) * (s.getReg .x31))) (p := pcAt 512) (by decide)
  have w3 : s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x10 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x7 ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))).setPC (pcAt 513))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 512) (rd := .x7) (rs1 := .x7) (rs2 := .x10) (by decide) rfl rfl (show s3.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) from (Eq.trans (f3 .x7 (by decide)) w2)) (show s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) from w3)
  have sp4 := reg_write_spec (s := s3) (rd := .x7) (v := ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) (p := pcAt 513) (by decide)
  have w4 : s4.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x7 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x27 ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))).setPC (pcAt 514))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 513) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))) (show s4.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1))))
  have sp5 := reg_write_spec (s := s4) (rd := .x27) (v := ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))) (p := pcAt 514) (by decide)
  have w5 : s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x27 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x10 (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)).setPC (pcAt 515))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sltu (regions := regions) (s := s5) (idx := 514) (rd := .x10) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) from w5) (show s5.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))
  have sp6 := reg_write_spec (s := s5) (rd := .x10) (v := (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) (p := pcAt 515) (by decide)
  have w6 : s6.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) := sp6.2.1
  have f6 : ∀ r, r ≠ .x10 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))).setPC (pcAt 516))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_add (regions := regions) (s := s6) (idx := 515) (rd := .x28) (rs1 := .x28) (rs2 := .x7) (by decide) rfl rfl (show s6.getReg .x28 = (s.getReg .x28) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))) (show s6.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) from (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))) (p := pcAt 516) (by decide)
  have w7 : s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))).setPC (pcAt 517))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_add (regions := regions) (s := s7) (idx := 516) (rd := .x28) (rs1 := .x28) (rs2 := .x10) (by decide) rfl rfl (show s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) from w7) (show s7.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) from (Eq.trans (f7 .x10 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))) (p := pcAt 517) (by decide)
  have w8 : s8.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x6 (by decide)) (Eq.trans (f7 .x6 (by decide)) (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))))
  · exact (Eq.trans (f8 .x7 (by decide)) (Eq.trans (f7 .x7 (by decide)) (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4))))
  · exact (Eq.trans (f8 .x10 (by decide)) (Eq.trans (f7 .x10 (by decide)) w6))
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) (Eq.trans (f6 .x27 (by decide)) w5)))
  · exact w8
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h7 : r ≠ .x7 := by intro h; apply hr; simp [h]
    have h10 : r ≠ .x10 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h10) (Eq.trans (f5 r h27) (Eq.trans (f4 r h7) (Eq.trans (f3 r h10) (Eq.trans (f2 r h7) (f1 r h6))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem cofmac_520 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 520)
     :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt 528 ∧
      s'.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) ∧
      s'.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) ∧
      s'.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) ∧
      s'.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x7, .x10, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x6 ((s.getReg .x29) * (s.getReg .x31))).setPC (pcAt 521))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 520) (rd := .x6) (rs1 := .x29) (rs2 := .x31) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl) (show s.getReg .x31 = (s.getReg .x31) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x6) (v := ((s.getReg .x29) * (s.getReg .x31))) (p := pcAt 521) (by decide)
  have w1 : s1.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x7 (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))).setPC (pcAt 522))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulhsu (regions := regions) (s := s1) (idx := 521) (rd := .x7) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x31 = (s.getReg .x31) from (f1 .x31 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x7) (v := (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))) (p := pcAt 522) (by decide)
  have w2 : s2.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x10 ((s.getReg .x30) * (s.getReg .x31))).setPC (pcAt 523))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 522) (rd := .x10) (rs1 := .x30) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x30 = (s.getReg .x30) from (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))) (show s2.getReg .x31 = (s.getReg .x31) from (Eq.trans (f2 .x31 (by decide)) (f1 .x31 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x10) (v := ((s.getReg .x30) * (s.getReg .x31))) (p := pcAt 523) (by decide)
  have w3 : s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x10 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x7 ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))).setPC (pcAt 524))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 523) (rd := .x7) (rs1 := .x7) (rs2 := .x10) (by decide) rfl rfl (show s3.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) from (Eq.trans (f3 .x7 (by decide)) w2)) (show s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) from w3)
  have sp4 := reg_write_spec (s := s3) (rd := .x7) (v := ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) (p := pcAt 524) (by decide)
  have w4 : s4.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x7 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x27 ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))).setPC (pcAt 525))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 524) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))) (show s4.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1))))
  have sp5 := reg_write_spec (s := s4) (rd := .x27) (v := ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))) (p := pcAt 525) (by decide)
  have w5 : s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x27 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x10 (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)).setPC (pcAt 526))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sltu (regions := regions) (s := s5) (idx := 525) (rd := .x10) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) from w5) (show s5.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))
  have sp6 := reg_write_spec (s := s5) (rd := .x10) (v := (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) (p := pcAt 526) (by decide)
  have w6 : s6.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) := sp6.2.1
  have f6 : ∀ r, r ≠ .x10 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))).setPC (pcAt 527))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_add (regions := regions) (s := s6) (idx := 526) (rd := .x28) (rs1 := .x28) (rs2 := .x7) (by decide) rfl rfl (show s6.getReg .x28 = (s.getReg .x28) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))) (show s6.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) from (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))) (p := pcAt 527) (by decide)
  have w7 : s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))).setPC (pcAt 528))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_add (regions := regions) (s := s7) (idx := 527) (rd := .x28) (rs1 := .x28) (rs2 := .x10) (by decide) rfl rfl (show s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) from w7) (show s7.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) from (Eq.trans (f7 .x10 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))) (p := pcAt 528) (by decide)
  have w8 : s8.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x6 (by decide)) (Eq.trans (f7 .x6 (by decide)) (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))))
  · exact (Eq.trans (f8 .x7 (by decide)) (Eq.trans (f7 .x7 (by decide)) (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4))))
  · exact (Eq.trans (f8 .x10 (by decide)) (Eq.trans (f7 .x10 (by decide)) w6))
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) (Eq.trans (f6 .x27 (by decide)) w5)))
  · exact w8
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h7 : r ≠ .x7 := by intro h; apply hr; simp [h]
    have h10 : r ≠ .x10 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h10) (Eq.trans (f5 r h27) (Eq.trans (f4 r h7) (Eq.trans (f3 r h10) (Eq.trans (f2 r h7) (f1 r h6))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

theorem cofmac_531 {regions : MemoryRegions} {s : State} 
    (hpc : s.pc = pcAt 531)
     :
    ∃ s', GuardedRuns regions s s' 8 11 ∧
      s'.pc = pcAt 539 ∧
      s'.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) ∧
      s'.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) ∧
      s'.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) ∧
      s'.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) ∧
      s'.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) ∧
      (∀ r : Reg, r ∉ ([.x6, .x7, .x10, .x27, .x28] : List Reg) → s'.getReg r = s.getReg r) ∧
      (∀ a : Word, s'.getMem a = s.getMem a) := by
  let s1 := ((s.setReg .x6 ((s.getReg .x29) * (s.getReg .x31))).setPC (pcAt 532))
  have r1 : GuardedRuns regions s s1 1 2 :=
    step_mul (regions := regions) (s := s) (idx := 531) (rd := .x6) (rs1 := .x29) (rs2 := .x31) (by decide) hpc rfl (show s.getReg .x29 = (s.getReg .x29) by rfl) (show s.getReg .x31 = (s.getReg .x31) by rfl)
  have sp1 := reg_write_spec (s := s) (rd := .x6) (v := ((s.getReg .x29) * (s.getReg .x31))) (p := pcAt 532) (by decide)
  have w1 : s1.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) := sp1.2.1
  have f1 : ∀ r, r ≠ .x6 → s1.getReg r = s.getReg r := sp1.2.2.1
  have m1 : ∀ a, s1.getMem a = s.getMem a := sp1.2.2.2
  let s2 := ((s1.setReg .x7 (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))).setPC (pcAt 533))
  have r2 : GuardedRuns regions s1 s2 1 2 :=
    step_mulhsu (regions := regions) (s := s1) (idx := 532) (rd := .x7) (rs1 := .x31) (rs2 := .x29) (by decide) rfl rfl (show s1.getReg .x31 = (s.getReg .x31) from (f1 .x31 (by decide))) (show s1.getReg .x29 = (s.getReg .x29) from (f1 .x29 (by decide)))
  have sp2 := reg_write_spec (s := s1) (rd := .x7) (v := (rv64_mulhsu (s.getReg .x31) (s.getReg .x29))) (p := pcAt 533) (by decide)
  have w2 : s2.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) := sp2.2.1
  have f2 : ∀ r, r ≠ .x7 → s2.getReg r = s1.getReg r := sp2.2.2.1
  have m2 : ∀ a, s2.getMem a = s1.getMem a := sp2.2.2.2
  let s3 := ((s2.setReg .x10 ((s.getReg .x30) * (s.getReg .x31))).setPC (pcAt 534))
  have r3 : GuardedRuns regions s2 s3 1 2 :=
    step_mul (regions := regions) (s := s2) (idx := 533) (rd := .x10) (rs1 := .x30) (rs2 := .x31) (by decide) rfl rfl (show s2.getReg .x30 = (s.getReg .x30) from (Eq.trans (f2 .x30 (by decide)) (f1 .x30 (by decide)))) (show s2.getReg .x31 = (s.getReg .x31) from (Eq.trans (f2 .x31 (by decide)) (f1 .x31 (by decide))))
  have sp3 := reg_write_spec (s := s2) (rd := .x10) (v := ((s.getReg .x30) * (s.getReg .x31))) (p := pcAt 534) (by decide)
  have w3 : s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) := sp3.2.1
  have f3 : ∀ r, r ≠ .x10 → s3.getReg r = s2.getReg r := sp3.2.2.1
  have m3 : ∀ a, s3.getMem a = s2.getMem a := sp3.2.2.2
  let s4 := ((s3.setReg .x7 ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))).setPC (pcAt 535))
  have r4 : GuardedRuns regions s3 s4 1 1 :=
    step_add (regions := regions) (s := s3) (idx := 534) (rd := .x7) (rs1 := .x7) (rs2 := .x10) (by decide) rfl rfl (show s3.getReg .x7 = (rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) from (Eq.trans (f3 .x7 (by decide)) w2)) (show s3.getReg .x10 = ((s.getReg .x30) * (s.getReg .x31)) from w3)
  have sp4 := reg_write_spec (s := s3) (rd := .x7) (v := ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) (p := pcAt 535) (by decide)
  have w4 : s4.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) := sp4.2.1
  have f4 : ∀ r, r ≠ .x7 → s4.getReg r = s3.getReg r := sp4.2.2.1
  have m4 : ∀ a, s4.getMem a = s3.getMem a := sp4.2.2.2
  let s5 := ((s4.setReg .x27 ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))).setPC (pcAt 536))
  have r5 : GuardedRuns regions s4 s5 1 1 :=
    step_add (regions := regions) (s := s4) (idx := 535) (rd := .x27) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s4.getReg .x27 = (s.getReg .x27) from (Eq.trans (f4 .x27 (by decide)) (Eq.trans (f3 .x27 (by decide)) (Eq.trans (f2 .x27 (by decide)) (f1 .x27 (by decide)))))) (show s4.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1))))
  have sp5 := reg_write_spec (s := s4) (rd := .x27) (v := ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31)))) (p := pcAt 536) (by decide)
  have w5 : s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) := sp5.2.1
  have f5 : ∀ r, r ≠ .x27 → s5.getReg r = s4.getReg r := sp5.2.2.1
  have m5 : ∀ a, s5.getMem a = s4.getMem a := sp5.2.2.2
  let s6 := ((s5.setReg .x10 (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)).setPC (pcAt 537))
  have r6 : GuardedRuns regions s5 s6 1 1 :=
    step_sltu (regions := regions) (s := s5) (idx := 536) (rd := .x10) (rs1 := .x27) (rs2 := .x6) (by decide) rfl rfl (show s5.getReg .x27 = ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))) from w5) (show s5.getReg .x6 = ((s.getReg .x29) * (s.getReg .x31)) from (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))
  have sp6 := reg_write_spec (s := s5) (rd := .x10) (v := (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) (p := pcAt 537) (by decide)
  have w6 : s6.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) := sp6.2.1
  have f6 : ∀ r, r ≠ .x10 → s6.getReg r = s5.getReg r := sp6.2.2.1
  have m6 : ∀ a, s6.getMem a = s5.getMem a := sp6.2.2.2
  let s7 := ((s6.setReg .x28 ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))).setPC (pcAt 538))
  have r7 : GuardedRuns regions s6 s7 1 1 :=
    step_add (regions := regions) (s := s6) (idx := 537) (rd := .x28) (rs1 := .x28) (rs2 := .x7) (by decide) rfl rfl (show s6.getReg .x28 = (s.getReg .x28) from (Eq.trans (f6 .x28 (by decide)) (Eq.trans (f5 .x28 (by decide)) (Eq.trans (f4 .x28 (by decide)) (Eq.trans (f3 .x28 (by decide)) (Eq.trans (f2 .x28 (by decide)) (f1 .x28 (by decide)))))))) (show s6.getReg .x7 = ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))) from (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4)))
  have sp7 := reg_write_spec (s := s6) (rd := .x28) (v := ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31))))) (p := pcAt 538) (by decide)
  have w7 : s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) := sp7.2.1
  have f7 : ∀ r, r ≠ .x28 → s7.getReg r = s6.getReg r := sp7.2.2.1
  have m7 : ∀ a, s7.getMem a = s6.getMem a := sp7.2.2.2
  let s8 := ((s7.setReg .x28 (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))).setPC (pcAt 539))
  have r8 : GuardedRuns regions s7 s8 1 1 :=
    step_add (regions := regions) (s := s7) (idx := 538) (rd := .x28) (rs1 := .x28) (rs2 := .x10) (by decide) rfl rfl (show s7.getReg .x28 = ((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) from w7) (show s7.getReg .x10 = (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64) from (Eq.trans (f7 .x10 (by decide)) w6))
  have sp8 := reg_write_spec (s := s7) (rd := .x28) (v := (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64))) (p := pcAt 539) (by decide)
  have w8 : s8.getReg .x28 = (((s.getReg .x28) + ((rv64_mulhsu (s.getReg .x31) (s.getReg .x29)) + ((s.getReg .x30) * (s.getReg .x31)))) + (if ((s.getReg .x27) + ((s.getReg .x29) * (s.getReg .x31))).ult ((s.getReg .x29) * (s.getReg .x31)) then (1#64) else 0#64)) := sp8.2.1
  have f8 : ∀ r, r ≠ .x28 → s8.getReg r = s7.getReg r := sp8.2.2.1
  have m8 : ∀ a, s8.getMem a = s7.getMem a := sp8.2.2.2
  refine ⟨s8, r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8, rfl, ?_ , ?_ , ?_ , ?_ , ?_ , ?_, ?_⟩
  · exact (Eq.trans (f8 .x6 (by decide)) (Eq.trans (f7 .x6 (by decide)) (Eq.trans (f6 .x6 (by decide)) (Eq.trans (f5 .x6 (by decide)) (Eq.trans (f4 .x6 (by decide)) (Eq.trans (f3 .x6 (by decide)) (Eq.trans (f2 .x6 (by decide)) w1)))))))
  · exact (Eq.trans (f8 .x7 (by decide)) (Eq.trans (f7 .x7 (by decide)) (Eq.trans (f6 .x7 (by decide)) (Eq.trans (f5 .x7 (by decide)) w4))))
  · exact (Eq.trans (f8 .x10 (by decide)) (Eq.trans (f7 .x10 (by decide)) w6))
  · exact (Eq.trans (f8 .x27 (by decide)) (Eq.trans (f7 .x27 (by decide)) (Eq.trans (f6 .x27 (by decide)) w5)))
  · exact w8
  · intro r hr
    have h6 : r ≠ .x6 := by intro h; apply hr; simp [h]
    have h7 : r ≠ .x7 := by intro h; apply hr; simp [h]
    have h10 : r ≠ .x10 := by intro h; apply hr; simp [h]
    have h27 : r ≠ .x27 := by intro h; apply hr; simp [h]
    have h28 : r ≠ .x28 := by intro h; apply hr; simp [h]
    exact (Eq.trans (f8 r h28) (Eq.trans (f7 r h28) (Eq.trans (f6 r h10) (Eq.trans (f5 r h27) (Eq.trans (f4 r h7) (Eq.trans (f3 r h10) (Eq.trans (f2 r h7) (f1 r h6))))))))
  · intro a; exact (Eq.trans (m8 a) (Eq.trans (m7 a) (Eq.trans (m6 a) (Eq.trans (m5 a) (Eq.trans (m4 a) (Eq.trans (m3 a) (Eq.trans (m2 a) (m1 a))))))))

end HermiteSVP.Rank4Research
